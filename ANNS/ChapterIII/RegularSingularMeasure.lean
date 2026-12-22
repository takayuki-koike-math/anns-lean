module

public import ANNS.ChapterIII.RegularImageSplit

/-! # ANNS III.2.96. Vanishing Hausdorff measure in one less than the real dimension. -/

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
open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Metric
variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q : R.space)
    {S : LocRingSpC} (f : T ⟶ R)

theorem image_dim (ht : IsComplexSpace T) (hr : Reduced T)
    (hd : ∀ x, localDim T x ≤ p) :
    dimH (visible h a q (T := T) f.val.base univ) ≤ ↑(p*2) := by
  induction p generalizing T with
  | zero =>
    have hs : singular T = ∅ := smooth_singular (smooth_zero ht hr
      fun z => le_antisymm (hd z) (by simpa using Dimension.nonneg T z))
    rw [visible_split,hs]
    have he : visible h a q (T := T) f.val.base ∅ = ∅ := by simp [visible]
    rw [he,union_empty]
    exact regular_dim h a q f ht hd
  | succ p ih =>
    obtain ⟨_,hk,hk',_⟩ := canonical ht (SingularLocus.analytic ht)
    rw [visible_split, ← visible_singular h a q f ht,dimH_union]
    exact max_le (regular_dim h a q f ht hd)
      ((ih _ hk hk' (smaller ht hr hd)).trans
        (Nat.cast_le.mpr (Nat.mul_le_mul_right 2 (Nat.le_succ _))))

theorem singular_image_dim (ht : IsComplexSpace T) (hr : Reduced T)
    (hd : ∀ x, localDim T x ≤ p.succ) :
    dimH (visible h a q (T := T) f.val.base (singular T)) ≤ ↑(p*2) := by
  obtain ⟨_,hk,hk',_⟩ := canonical ht (SingularLocus.analytic ht)
  rw [← visible_singular h a q f ht]
  exact image_dim h a q _ hk hk' (smaller ht hr hd)

/-- The singular locus is small in every ambient chart, including in the
reducible case and without a parametrizing resolution. -/
theorem singular_dim (ha : AnalyticSubset R A)
    (hp : ∀ z, localDim (subspace R A) z ≤ p.succ) :
    dimH (a.coord q '' (singularPart R A ∩ (a.coord q).source)) ≤ ↑(p*2) := by
  obtain ⟨_,hk,hk',_⟩ := canonical (example_2_31_i h) ha
  exact singular_image_dim h a q (vanishing R A).inclusionMap hk hk' hp

theorem singular_null (ha : AnalyticSubset R A)
    (hp : ∀ z, localDim (subspace R A) z ≤ p.succ) :
    Measure.hausdorffMeasure (↑(p*2+1) : ℝ)
      (a.coord q '' (singularPart R A ∩ (a.coord q).source)) = 0 := by
  have hh : (↑(p*2) : ℝ≥0∞) < ((↑(p*2+1) : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast Nat.lt_succ_self (p*2)
  simpa using hausdorffMeasure_of_dimH_lt ((singular_dim h a q ha hp).trans_lt hh)

end ANNS.ChapterIII.RegularIntegration
