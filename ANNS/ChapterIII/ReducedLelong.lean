module

public import ANNS.ChapterIII.DivisorLelongNumber
public import ANNS.ChapterIII.SingularLocus
public import ANNS.ChapterIII.ClosedAnalyticImage

/-! # ANNS III.2.102. Generic number one for local equations of arbitrary reduced hypersurfaces -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open DefiningIdeal AnalyticGeometry.Codimension

theorem regular_dense (hR : IsComplexSpace R) (ha : AnalyticSubset R A) :
    A ⊆ closure (regularPart R A) ∧ AnalyticSubset R (singularPart R A) := by
  obtain ⟨he,hc,hr,_⟩ := canonical hR ha
  refine ⟨?_,IdealComparison.image_analytic _ _ (theorem_2_163 hR ha).1
    (SingularLocus.analytic hc)⟩
  intro x hx
  let I := vanishing R A
  let y : I.base := ⟨x,he.ge hx⟩
  exact mem_closure_image I.inclusion_closed.continuous.continuousAt
    (SingularLocus.dense hc hr y)

theorem reduced_one [NeZero n] (a : h.chart.atlas.Pure n)
    (ha : Hypersurface R A) (hr : x ∈ regularPart R A)
    {s : Sections R.space U} (hx : x ∈ U)
    {u : R.space → ℂ} (hu : ∀ z : U,R.value z s = u z.val)
    (he : (vanishing R A).atPoint x = Ideal.span {germAt R hx s}) :
    h.chart.atlas.lelong (Poles.single ∘ u) x = 1 := by
  have ho := smooth_order ha hr he
  have hn : germAt R hx s ≠ 0 := by
    intro hz
    rw [hz,(pointOrder_top h).mpr rfl] at ho
    simp at ho
  rw [stalk_number (h := h) a hx hu hn,ho]
  simp

theorem generic_one [NeZero n] (a : h.chart.atlas.Pure n) (ha : Hypersurface R A) :
    AnalyticSubset R (singularPart R A) ∧ A ⊆ closure (A \ singularPart R A) ∧
    ∀ x ∈ A \ singularPart R A,∀ (U : Opens R.space) (hx : x ∈ U)
      (s : Sections R.space U) (u : R.space → ℂ), (∀ z : U,R.value z s = u z.val) →
      (vanishing R A).atPoint x = Ideal.span {germAt R hx s} →
        h.chart.atlas.lelong (Poles.single ∘ u) x = 1 := by
  obtain ⟨hd,hs⟩ := regular_dense (example_2_31_i h) ha.2.1
  refine ⟨hs,?_,?_⟩
  · apply hd.trans
    apply closure_mono
    rw [parts ha.2.1]
    exact fun _ hx ↦ ⟨SmoothLocus.regularPart_sub ha.2.1 hx,fun e ↦ e.2 hx⟩
  intro x hx U hx' s u hu he
  rw [parts ha.2.1] at hx
  exact reduced_one (h := h) a ha (by by_contra h'; exact hx.2 ⟨hx.1,h'⟩) hx' hu he

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
