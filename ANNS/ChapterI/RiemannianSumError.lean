module

public import ANNS.ChapterI.RiemannianGradientSum

/-! # Cancellation of the differentiated partition in a finite norm estimate
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.RiemannianCutoff
open Metric Manifold

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem sum_error (a b : ι → V) (w C : ι → ℝ) (r L d : ℝ)
    (hw : ∑ i,w i ≤ 1) (hl : 0 < L) (hd : 0 < d) (hC : d * (∑ i,C i) ≤ L)
    (hc : ∀ i,‖b i‖ ≤ C i) (hr : r • (∑ i,b i) = 0)
    (h : ∀ i,‖a i - r • b i‖ ≤ w i * (4*L) + d * ‖b i‖) :
    ‖∑ i,a i‖ ≤ 5 * L := by
  have he : ∑ i,a i = ∑ i,(a i - r • b i) := by
    rw [Finset.sum_sub_distrib,← Finset.smul_sum,hr,sub_zero]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  have h₁ := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hc i)) hd.le).trans hC
  linarith [mul_le_mul_of_nonneg_right hw hl.le]

theorem value_error (a w : ι → ℝ) (r d : ℝ) (hw : ∑ i,w i = 1)
    (h : ∀ i,|a i - w i * r| ≤ w i * d) :
    |(∑ i,a i) - r| ≤ d := by
  have he : (∑ i,a i) - r = ∑ i,(a i - w i * r) := by
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hw,one_mul]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans ?_)
  rw [← Finset.sum_mul,hw,one_mul]

end ANNS.RiemannianCutoff
