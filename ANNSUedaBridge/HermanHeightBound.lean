module

public import ANNSUedaBridge.HermanPhiControl

/-! # ANNS III.3.11. Growth of the arithmetic iteration before and after the breakpoint. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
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
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}
open ANNS.ChapterI
variable {v : ℕ → ℝ}

theorem exp_tangent (x y : ℝ) : Real.exp x * (y-x+1) ≤ Real.exp y := by
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le).trans
  rw [← Real.exp_add,add_sub_cancel]

theorem tangent_bound (l : x ≤ L) (r : ℝ) :
    Real.exp x * (r-x+1) ≤ action L r := by
  rw [action]
  split_ifs with t
  · apply le_trans _ (mul_le_mul_of_nonneg_right (exp_tangent x L) (by linarith : 0 ≤ r-L+1))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t)]) (Real.exp_pos x).le
  exact exp_tangent x r

theorem linear_gain (p : 0 ≤ x) (l : x ≤ L) (v : 2*x ≤ r) :
    (1+x/2)*r ≤ action L r := by
  apply le_trans _ (tangent_bound l r)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (by linarith : 0 ≤ r-x+1))
  nlinarith [mul_le_mul_of_nonneg_left v p]

end Herman
end
end ANNS.ChapterIII.Dynamics
