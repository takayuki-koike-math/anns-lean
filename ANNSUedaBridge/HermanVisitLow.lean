module

public import ANNSUedaBridge.HermanVisitSize

/-! # ANNS III.3.11. A low step permits inserting a complex fixed point. -/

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
theorem low_scale (h : Irrational θ) (a : scan θ x n ≤ cost θ n) :
    scan θ x (n+1) = Real.exp (scan θ x n) ∧
      scan θ x (n+1) ≤ (alpha θ n)⁻¹ := by
  rw [scan,low a]
  exact ⟨rfl,(Real.exp_le_exp.mpr a).trans_eq (Real.exp_log (inv_pos.mpr (alpha_pos h n)))⟩

theorem low_ratio (h : Irrational θ) (p : 1 ≤ D) (a : scan θ x n ≤ cost θ n) :
    1000 * radius θ x D (n+1) ≤ (alpha θ n)⁻¹ := by
  rw [radius]
  linarith [(low_scale h a).2,excess_ge h (show 0 ≤ 2*D by linarith) (n+1)]

theorem log_margin (p : Real.exp y / 2000 ≤ A) (s : Real.exp y / 2000 ≤ t) :
    y-1000 ≤ Real.log (min A t) := by
  have a := Real.log_le_log (by positivity : 0 < Real.exp y / 2000) (le_min p s)
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at a
  have b : Real.log 2000 ≤ 1000 := by
    have u : Real.log 50 ≤ 50 := Real.log_le_self (by norm_num)
    have v : Real.log 40 ≤ 40 := Real.log_le_self (by norm_num)
    rw [show (2000:ℝ) = 50*40 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  linarith
end Herman
end
end ANNS.ChapterIII.Dynamics
