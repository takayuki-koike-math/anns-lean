module

public import ANNSUedaBridge.BrjunoDisc

/-! # ANNS III.3.11. A summable geometric bound for the reciprocal square roots. -/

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

namespace Brjuno
open Schroeder SmallCycles
variable {θ : ℝ} {k n m i j N : ℕ}

theorem fib_exp (n : ℕ) : (1 / 4:ℝ) * ((6 / 5 : ℝ)^n)^2 ≤ Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [Nat.fib_add_two]
  | more n i j =>
    rw [show n+2+1 = n+1+2 from rfl,Nat.fib_add_two (n:=n+1),Nat.cast_add]
    rw [pow_succ (6 / 5:ℝ) n] at j
    rw [pow_succ (6 / 5:ℝ) (n+1),pow_succ (6 / 5:ℝ) n]
    nlinarith [sq_nonneg ((6/5:ℝ)^n)]

theorem root_growth (h : Irrational θ) (n : ℕ) :
    (1 / 2:ℝ) * (6 / 5:ℝ)^n ≤ Real.sqrt (denoms θ n) := by
  apply Real.le_sqrt_of_sq_le
  exact le_trans (le_of_eq (by ring)) ((fib_exp n).trans (fib_lower h n))

theorem inverse_root (h : Irrational θ) (n : ℕ) :
    (Real.sqrt (denoms θ n))⁻¹ ≤ 2 * (5 / 6:ℝ)^n := by
  refine (inv_anti₀ (by positivity) (root_growth h n)).trans_eq ?_
  rw [mul_inv_rev,← inv_pow]
  norm_num
  ring

end Brjuno
end
end ANNS.ChapterIII.Dynamics
