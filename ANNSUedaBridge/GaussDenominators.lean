module

public import ANNSUedaBridge.GaussTails

/-! # ANNS III.3.12. The preceding denominator and the exact recursion. -/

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


def previous (θ : ℝ) (n : ℕ) := ((GenContFract.of θ).contsAux n).b

theorem previous_zero (θ : ℝ) : previous θ 0 = 0 := by simp [previous]

theorem previous_succ (θ : ℝ) (n : ℕ) : previous θ (n+1) = denoms θ n := rfl

theorem previous_bound (θ : ℝ) (n : ℕ) :
    0 ≤ previous θ n ∧ previous θ n ≤ denoms θ n := by
  cases n with
  | zero => simp [previous_zero,den_zero]
  | succ n => exact ⟨(den_pos θ n).le,den_mono θ (Nat.le_succ n)⟩

theorem recurrence (h : Irrational θ) (n : ℕ) :
    denoms θ (n+1) = ⌊(alpha θ n)⁻¹⌋ * denoms θ n + previous θ n := by
  change ((GenContFract.of θ).contsAux (n+2)).b = _
  rw [contsAux_recurrence (part_den h n) rfl rfl]
  simp only [one_mul]
  rfl

def total (θ : ℝ) (n : ℕ) := denoms θ n + alpha θ n * previous θ n

theorem total_zero (θ : ℝ) : total θ 0 = 1 := by simp [total,previous_zero,den_zero]

theorem total_bounds (h : Irrational θ) (n : ℕ) :
    denoms θ n ≤ total θ n ∧ total θ n ≤ 2*denoms θ n := by
  obtain ⟨a,b⟩ := previous_bound θ n
  rw [total]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (alpha_pos h n).le a),
    by linarith [mul_le_of_le_one_left a (alpha_lt θ n).le]⟩

theorem total_pos (h : Irrational θ) (n : ℕ) : 0 < total θ n :=
  (den_pos θ n).trans_le (total_bounds h n).1

end Renormalization
end
end ANNS.ChapterIII.Dynamics
