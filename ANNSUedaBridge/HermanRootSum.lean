module

public import ANNSUedaBridge.HermanSize

/-! # ANNS III.3.11. Uniform control of the square roots of the Gauss weights. -/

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

theorem roots (h : Irrational θ) :
    Summable fun n => Real.sqrt (beta θ n) := by
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) ?_ (root_summable h)
  intro n
  rw [beta,Real.sqrt_inv]
  exact inv_anti₀ (Real.sqrt_pos.mpr (den_pos θ n)) (Real.sqrt_le_sqrt (total_bounds h n).1)

theorem root_sum (h : Irrational θ) : ∑' n, Real.sqrt (beta θ n) ≤ 8 := by
  have w (i : ℕ) : Real.sqrt (beta θ (i+2)) ≤ Real.sqrt (beta θ i) * (3/4) := by
    apply (Real.sqrt_le_sqrt (beta_pair h i)).trans
    rw [Real.sqrt_mul (beta_pos h _).le]
    exact mul_le_mul_of_nonneg_left (by rw [Real.sqrt_le_iff];norm_num) (Real.sqrt_nonneg _)
  have u : Real.sqrt (beta θ 0) ≤ 1 := by simp [beta_zero]
  have v : Real.sqrt (beta θ 1) ≤ 1 := by
    rw [beta_rec h,beta_zero,one_mul,Real.sqrt_le_iff]
    exact ⟨by norm_num,by simpa using (alpha_lt θ 0).le⟩
  linarith [geometric_pair (roots h) u v w]

theorem root_log (h : Irrational θ) (k : ℕ) :
    beta θ k * Real.log (total θ k) ≤ 2*Real.sqrt (beta θ k) := by
  apply (mul_le_mul_of_nonneg_left (log_root (total_one h k)) (beta_pos h k).le).trans
  rw [beta,Real.sqrt_inv,mul_left_comm]
  have p := Real.sqrt_pos.mpr (total_pos h k)
  rw [← Real.sq_sqrt (total_pos h k).le,Real.sqrt_sq p.le]
  exact le_of_eq (by field_simp)

end Herman
end
end ANNS.ChapterIII.Dynamics
