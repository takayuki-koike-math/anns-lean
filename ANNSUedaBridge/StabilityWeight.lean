module

public import ANNSUedaBridge.StabilityDyadic

/-! # ANNS III.3.11. A truncated logarithm for the cost of one divisor. -/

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
namespace Stability
open SiegelMajorant Brjuno
variable {e : ℕ → ℝ} {K : ℝ} {i j k n N : ℕ}


def toll (x : ℝ) (N : ℕ) : ℝ := min (-Real.log x) (N * Real.log 4)
def fee (K : ℝ) (i : ℕ) := Real.log 4 / size K i

theorem fee_nonneg (h : 0 < K) (i : ℕ) : 0 ≤ fee K i :=
  div_nonneg (Real.log_nonneg (by norm_num)) (size_pos h i).le

theorem Spaced.increment (h : Spaced e K) (i : ℕ) (hn : 2 ≤ n) :
    toll (e (n-1)) (i+1) ≤ toll (e (n-1)) i +
      fee K i * charge (test e K i) (size K i) n := by
  have hp := size_pos h.pos i
  by_cases u : Bad (test e K i) (size K i) n
  · rw [charge,ite_eq_left u,fee,div_mul_cancel₀ _ hp.ne',toll,toll]
    push_cast
    by_cases a : -Real.log (e (n-1)) ≤ (i:ℝ) * Real.log 4
    · rw [min_eq_left a]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))
    rw [min_eq_right (le_of_not_ge a)]
    refine (min_le_right _ _).trans ?_
    exact le_of_eq (by ring)
  have t : 1 ≤ e (n-1) * 4^i := by
    apply le_of_not_gt
    intro a
    exact u ⟨hn,div_lt_div_of_pos_right a hp⟩
  have b := Real.log_nonneg t
  rw [Real.log_mul (h.divisor (by omega : 0 < n-1)).ne' (by positivity),Real.log_pow] at b
  rw [charge,ite_eq_right u,mul_zero,add_zero,toll,toll,min_eq_left (by linarith :
    -Real.log (e (n-1)) ≤ (i:ℝ) * Real.log 4)]
  exact min_le_left _ _

end Stability
end
end ANNS.ChapterIII.Dynamics
