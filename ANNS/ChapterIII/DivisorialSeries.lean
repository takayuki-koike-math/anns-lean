module

public import ANNS.ChapterIII.ClosedPositiveManifold

/-! # ANNS III.2.103. Unordered sums of real multiples of the actual integration currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

variable {h a C K}

def term (F : Family h a C K ((n-1)*2)) (w : Component R → ℝ) (P : Component R) :
    Current h a C K := (w P : ℂ) • F.term P

def partialSum (F : Family h a C K ((n-1)*2)) (w : Component R → ℝ)
    (J : Finset (Component R)) := ∑ P ∈ J,term F w P

def WeakSum (F : Family h a C K ((n-1)*2)) (w : Component R → ℝ)
    (U₀ : Current h a C K) : Prop :=
  ∀ f,HasSum (fun P ↦ term F w P f) (U₀ f)

def Below (F : Family h a C K ((n-1)*2)) (w : Component R → ℝ)
    (U₀ : Current h a C K) : Prop :=
  ∀ J : Finset (Component R), Positive h a C K (U₀ - partialSum F w J)

variable {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}

theorem term_apply (F : Family h a C K ((n-1)*2)) (w : Component R → ℝ)
    (P : Component R) (f : FormTest h a C K) :
    term F w P f = (w P : ℂ) * F.term P f := rfl

theorem partial_apply (F : Family h a C K ((n-1)*2)) (w : Component R → ℝ)
    (J : Finset (Component R)) (f : FormTest h a C K) :
    partialSum F w J f = ∑ P ∈ J,term F w P f := sum_apply _ _ _

theorem WeakSum.tendsto (hw : WeakSum F w U₀) (f : FormTest h a C K) :
    Tendsto (fun J ↦ partialSum F w J f) atTop (𝓝 (U₀ f)) := by
  simp only [partial_apply]
  exact hw f

theorem WeakSum.unique (hu : WeakSum F w U₀) (hv : WeakSum F w V₀) : U₀ = V₀ :=
  ContinuousLinearMap.ext fun f ↦ (hu f).unique (hv f)

theorem WeakSum.residual (hw : WeakSum F w V₀) (hb : Below F w U₀) :
    Positive h a C K (U₀ - V₀) :=
  positive_limit (G := fun J ↦ U₀ - partialSum F w J) (l := atTop)
    (fun f ↦ tendsto_const_nhds.sub (hw.tendsto f)) (Eventually.of_forall hb)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
