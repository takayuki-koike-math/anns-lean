module

public import ANNSUedaBridge.BrjunoVertex

/-! # ANNS III.3.12. Exponential control of the accumulated small divisors. -/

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
open SiegelMajorant
variable {e : ℕ → ℝ} {q r : ℝ} {k n m i j N : ℕ}


variable {Q : ℕ → ℝ}


/-- Uniform factor for the small divisors alone. -/
def growth (Q : ℕ → ℝ) : ℝ := Real.exp (4 * ∑' i, weight Q i)

theorem growth_pos (Q : ℕ → ℝ) : 0 < growth Q := Real.exp_pos _

theorem delta_bound (h : Returns e Q) (b : Condition Q) (hn : 0 < n) :
    deltaSequence e n ≤ growth Q ^ n := by
  obtain ⟨N,v⟩ := h.unbounded n
  refine (partial_bound h hn v).trans (le_trans (Real.exp_le_exp.mpr (reserve_bound h b N n)) ?_)
  rw [mul_comm,Real.exp_natCast_mul,growth]

theorem normalized_bound (h : Returns e Q) (b : Condition Q) {c : ℕ → ℝ}
    (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j) (hc1 : c 1 = 1)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ coefficientSum c k)
    (n : ℕ) (hn : 0 < n) : c n ≤ (8 * growth Q) ^ n := by
  rw [mul_pow]
  exact (coefficient_majorant_constructed e c h.divisor hc hc1 ha n hn).trans
    (mul_le_mul (comparison_coeff_exp_bound n) (delta_bound h b hn)
      (deltaSequence_pos e h.divisor n).le (by positivity))

end Brjuno
end
end ANNS.ChapterIII.Dynamics
