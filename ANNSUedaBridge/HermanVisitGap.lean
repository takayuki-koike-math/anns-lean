module

public import ANNSUedaBridge.HermanGaussPair
public import ANNSUedaBridge.HermanCondition

/-! # ANNS III.3.11. The arithmetic action never shrinks a gap between nonnegative starting values. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
theorem exp_gap (p : 0 ≤ x) (h : x ≤ y) : y-x ≤ Real.exp y - Real.exp x := by
  have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,show x+(y-x) = y by ring] at u
  nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp p)) (sub_nonneg.mpr h)]

theorem action_gap (l : 0 ≤ L) (p : 0 ≤ x) (h : x ≤ y) :
    y-x ≤ action L y - action L x := by
  rcases le_total L x with q|q
  · rw [action,ite_eq_left (q.trans h),action,ite_eq_left q]
    nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp l)) (sub_nonneg.mpr h)]
  rw [low q]
  rcases le_total y L with u|u
  · rw [low u]
    exact exp_gap p h
  rw [action,ite_eq_left u]
  nlinarith [exp_gap p q,mul_nonneg (sub_nonneg.mpr (Real.one_le_exp l)) (sub_nonneg.mpr u)]
end Herman
end
end ANNS.ChapterIII.Dynamics
