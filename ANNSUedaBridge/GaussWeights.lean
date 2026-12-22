module

public import ANNSUedaBridge.GaussDenominators

/-! # ANNS III.3.12. Exact accumulated weights and their summability. -/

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
namespace Renormalization
open GenContFract Brjuno ANNS.ChapterIII.SmallCycles
variable {θ x A r s C : ℝ} {n m i j N : ℕ}


theorem total_rec (h : Irrational θ) (n : ℕ) :
    total θ (n+1) = (alpha θ n)⁻¹ * total θ n := by
  have ht := (alpha_pos h n).ne'
  rw [total,total,previous_succ,recurrence h,alpha_succ,Int.fract,
    mul_add,← mul_assoc,inv_mul_cancel₀ ht]
  ring

def beta (θ : ℝ) (n : ℕ) := (total θ n)⁻¹

theorem beta_zero (θ : ℝ) : beta θ 0 = 1 := by rw [beta,total_zero,inv_one]

theorem beta_pos (h : Irrational θ) (n : ℕ) : 0 < beta θ n := inv_pos.mpr (total_pos h n)

theorem beta_rec (h : Irrational θ) (n : ℕ) :
    beta θ (n+1) = beta θ n * alpha θ n := by
  rw [beta,beta,total_rec h,mul_inv_rev,inv_inv]

theorem root_summable (h : Irrational θ) :
    Summable (fun n => (Real.sqrt (denoms θ n))⁻¹) := by
  have hs : Summable fun n : ℕ => (5 / 6:ℝ)^n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (inverse_root h) (hs.mul_left 2)

theorem beta_summable (h : Irrational θ) : Summable (beta θ) := by
  apply Summable.of_nonneg_of_le (fun n => (beta_pos h n).le) _ (root_summable h)
  intro n
  apply inv_anti₀ (Real.sqrt_pos.mpr (den_pos θ n))
  have t : 1 ≤ Real.sqrt (denoms θ n) := Real.one_le_sqrt.mpr (den_one _ _)
  exact le_trans (by nlinarith [Real.sq_sqrt (den_pos θ n).le]) (total_bounds h n).1

end Renormalization
end
end ANNS.ChapterIII.Dynamics
