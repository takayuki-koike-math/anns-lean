module

public import ANNS.ChapterIII.RegularSliceTransversality
public import ANNS.ChapterIII.OrdinarySlices
public import ANNS.ChapterIII.RegularPrimeSlices

/-! # ANNS III.2.99 and 103. Almost all lines meet the active components transversely at ordinary points. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
open scoped ENNReal NNReal
open MeasureTheory.Measure
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (Transverse base)
variable (q : R.space) (L : H n →L[ℂ] H p)
open DivisorCurrent
open ComplexGeometry.AnalyticGeometry.Integration.Lelong
open Atlas VanishingOrder Along LocalEquation Principal
open Oka (HolGerm)
open scoped Weierstrass
variable {F : Along.Family R} (P : Weil.Component R) (M : H n →L[ℂ] H (n-1))

theorem clean_slices :
    ∀ᵐ y ∂(volume : Measure (Model (n-1))), Clean h a q M P y := by
  have hc : closure (P.val \ ∅) = P.val := by rw [sdiff_empty,P.closed.closure_eq]
  filter_upwards [transverse_ae h a P.property.1 (prime_dimension h a P).2 q M
    (Modification.empty_analytic R) hc] with y hy x hx he
  exact ⟨(hy x hx he).1,(hy x hx he).2.2⟩

theorem ordinary_prime (hf : NonvanishingGerms F) :
    ∀ᵐ t ∂(volume : Measure (Model (n-1))), ∀ x ∈ P.val ∩ (a.coord q).source,
      base M (a.coord q x) = t → Ordinary h a q M F P x := by
  obtain ⟨hb,_,hd⟩ := proper_exceptional (hyper h P) P.property.2.1 (exponent_cast h hf P)
  exact transverse_ae h a P.property.1 (prime_dimension h a P).2 q M hb hd

include K in
theorem ordinary_active (hf : NonvanishingGerms F) :
    ∀ᵐ t ∂(volume : Measure (Model (n-1))), OrdinarySlice h a q M F t := by
  let I := {P : Weil.Component R | amount F P ≠ 0}
  have hc : I.Countable := countable_active (zeroDivisor h hf) K
  let := hc.to_subtype
  have ht := ae_all_iff.mpr (fun i : I => ordinary_prime h a q i.val M hf)
  exact ht.mono (fun _ hy P hp => hy ⟨P,hp⟩)

end ANNS.ChapterIII.RegularIntegration

