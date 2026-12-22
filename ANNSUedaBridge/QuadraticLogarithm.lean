module

public import ANNSUedaBridge.BrjunoConvergentReturn

/-! # ANNS III.3.12. A necessary arithmetic bound from a single periodic point. -/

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

namespace Quadratic
open SmallCycles
variable {θ : ℝ} {μ c : ℂ} {f g h : ℂ → ℂ} {n : ℕ}

open Brjuno Schroeder

theorem bound_power (θ : ℝ) (n : ℕ) (hn : 0 < n) :
    bound 2 (rot θ) n ^ (2^n-1:ℕ) = gap (rot θ) n := by
  have t : (2^n-1:ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn.ne')
  rw [bound,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _),inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr t),Real.rpow_one,gap,norm_sub_rev]

theorem lower_log {θ : ℝ} {r : ℝ} (p : 0 < r)
    (v : ∀ n : ℕ, 0 < n → r ≤ bound 2 (rot θ) n) (n : ℕ) (hn : 0 < n) :
    ((2^n-1 : ℕ):ℝ) * Real.log r ≤ Real.log (gap (rot θ) n) := by
  have u := Real.log_le_log (pow_pos p (2^n-1:ℕ))
    (pow_le_pow_left₀ p.le (v n hn) (2^n-1:ℕ))
  rwa [bound_power θ n hn,Real.log_pow] at u

theorem convergent_log (h : Irrational θ) {r : ℝ} (p : 0 < r)
    (v : ∀ n : ℕ, 0 < n → r ≤ bound 2 (rot θ) n) (n : ℕ) :
    Real.log (denoms θ (n+1)) ≤ Real.log (2 * Real.pi) -
      ((2 ^ index θ n - 1:ℕ):ℝ) * Real.log r := by
  have u := (lower_log p v _ (index_pos h n)).trans
    (Real.log_le_log ((returns h).divisor _ (index_pos h n)) (return_upper h n))
  rw [Real.log_div (by positivity) (den_pos θ _).ne'] at u
  linarith

end Quadratic
end
end ANNS.ChapterIII.Dynamics
