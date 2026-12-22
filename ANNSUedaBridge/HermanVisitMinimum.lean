module

public import ANNSUedaBridge.HermanVisitLow

/-! # ANNS III.3.11. The minimum of the logarithmic cost and current height controls both branches. -/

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
theorem scan_min (h : Irrational θ) (x : ℝ) (n : ℕ) :
    Real.exp (min (cost θ n) (scan θ x n)) ≤ scan θ x (n+1) ∧
      scan θ x n - min (cost θ n) (scan θ x n) ≤ alpha θ n * scan θ x (n+1) := by
  rcases le_total (scan θ x n) (cost θ n) with l|l
  · rw [min_eq_right l,(low_scale h l).1,sub_self]
    exact ⟨le_rfl,(mul_pos (alpha_pos h _) (Real.exp_pos _)).le⟩
  rw [min_eq_left l,scan,high h l,← mul_assoc,mul_inv_cancel₀ (alpha_pos h n).ne',one_mul]
  have v : Real.exp (cost θ n) = (alpha θ n)⁻¹ :=
    Real.exp_log (inv_pos.mpr (alpha_pos h n))
  rw [v]
  exact ⟨le_mul_of_one_le_right (inv_pos.mpr (alpha_pos h n)).le (by linarith),by linarith⟩

theorem scan_log (h : Irrational θ) (p : 1 ≤ D) (s : 16000*D ≤ x) (n : ℕ) :
    min (cost θ n) (scan θ x n) - 1000 ≤
      Real.log (min (alpha θ n)⁻¹ (radius θ x D (n+1))) := by
  apply log_margin
  · have v := Real.exp_le_exp.mpr (min_le_left (cost θ n) (scan θ x n))
    rw [cost,Real.exp_log (inv_pos.mpr (alpha_pos h n))] at v
    unfold cost
    linarith [inv_large θ h n]
  exact (div_le_div_of_nonneg_right (scan_min h x n).1 (by norm_num)).trans
    (radius_lower h p s _)
end Herman
end
end ANNS.ChapterIII.Dynamics
