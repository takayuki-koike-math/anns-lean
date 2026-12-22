module

public import ANNS.ChapterIII.RegularProjectedSlices
public import ANNS.ChapterIII.TransverseSlices

/-! # ANNS III.2.99. Images of proper analytic subsets under linear projections in a chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3080000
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
variable (r : T ⟶ R) {E : Set T.space}

/-- A projected set of smaller real Hausdorff dimension has measure zero
for the paired ordinary volume on the base. -/
theorem projected_null {D : Set (H n)} (hd : dimH D < ↑(p*2)) :
    volume (base L '' D) = 0 := by
  let m := Module.finrank ℝ (Model p)
  have hm : m = p * 2 := by
    change Module.finrank ℝ (Fin (p*2) → ℝ) = p*2
    simp
  have ht := ((base L).lipschitzWith.dimH_image_le D).trans_lt hd
  apply absolutelyContinuous_isAddHaarMeasure volume (hausdorffMeasure (m : ℝ))
  have hh : dimH (base L '' D) < ((m : ℝ≥0) : ℝ≥0∞) := by simpa only [hm,ENNReal.coe_natCast] using ht
  simpa using hausdorffMeasure_of_dimH_lt hh

theorem projected_exception (ht : IsComplexSpace T)
    (hd : ∀ x, localDim T x ≤ p) (he : AnalyticSubset T E) (hc : Dense Eᶜ) :
    volume (base L '' visible h a q (T := T) r.val.base E) = 0 := by
  obtain ⟨_,hk,hr,_⟩ := canonical ht he
  have hh (y : (subspace T E).space) := (closed_drop ht he hc y).trans (hd _)
  have hrange := (vanishing T E).inclusion_range.trans (support_vanishing he)
  rw [← visible_comp h a q r (vanishing T E).inclusionMap hrange]
  cases p with
  | zero =>
    have hem (y : (subspace T E).space) : False := by
      obtain ⟨d,hv⟩ := local_finite hk y
      have hb := hh y
      rw [hv,← Nat.cast_succ] at hb
      exact (Nat.not_succ_le_zero _) (Nat.cast_le.mp hb)
    have hz : (univ : Set (subspace T E).space) = ∅ := eq_empty_of_forall_notMem fun y _ => hem y
    rw [hz]
    simp [visible]
  | succ p =>
    have hs (y : (subspace T E).space) : localDim (subspace T E) y ≤ p := by
      obtain ⟨d,hv⟩ := local_finite hk y
      have hb := hh y
      rw [hv,← Nat.cast_succ] at hb
      rw [hv]
      exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp hb))
    apply projected_null L
    exact (image_dim h a q _ hk hr hs).trans_lt (Nat.cast_lt.mpr (by omega))

end ANNS.ChapterIII.RegularIntegration

