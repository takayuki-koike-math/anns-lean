module

public import ANNS.ChapterIII.RegularSliceTransversality
public import ANNS.ChapterIII.LocalSiuPotential
public import ANNS.ChapterIII.PrimeIntegration

/-! # ANNS III.2.103. Almost every parallel fibre meets the given prime regularly and transversely -/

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

open Atlas.Potential
variable {P : Component R} {u : R.space → ℂ} {Ω : Opens (H n)}

def Clean (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q : R.space)
    (L : H n →L[ℂ] H (n-1)) (P : Component R) (t : Model (n-1)) : Prop :=
  ∀ x ∈ P.val ∩ (a.coord q).source,base L (a.coord q x) = t →
    x ∈ regularPart R P.val ∧ Transverse h a q L P.val x


variable (β : H n ≃L[ℂ] ℂ × H (n-1))
    {y : Model (n-1)} {t : ℂ} {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem clean_ae (ht : IsIntegral h a C K P.val (n-1) T₀) (q : R.space)
    (L : H n →L[ℂ] H (n-1)) :
    ∀ᵐ y ∂(volume : Measure (Model (n-1))),Clean h a q L P y := by
  obtain ⟨ha,hp,_⟩ := ht.formula
  have hc : closure (P.val \ ∅) = P.val := by rw [sdiff_empty,P.closed.closure_eq]
  filter_upwards [RegularIntegration.transverse_ae h a ha hp q L (Modification.empty_analytic R) hc]
    with y hy x hx he
  exact ⟨(hy x hx he).1,(hy x hx he).2.2⟩

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
