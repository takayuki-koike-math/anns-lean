module

public import ANNSUedaBridge.CircleBrjunoWidth

/-! # ANNS III.3.11. The small divisor and the uniform truncation scale. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}

/-- Here k is a logarithmic scale and q is a denominator (used as a real
number). Only the frequencies with 2 |n| ≤ q will be inverted. -/
structure Stage (θ k q d : ℝ) : Prop where
  large : 1 ≤ k
  one : 1 ≤ q
  upper : q ≤ Real.exp k
  prod : d * q = 64 * k
  small : ∀ j : ℕ, 0 < j → 2*(j:ℝ) ≤ q →
    2/q ≤ Schroeder.gap (SmallCycles.rot θ) j

theorem stage (h : Irrational θ) (i : ℕ) : Stage θ (level i) (cutoff θ i) (debit θ i) :=
  ⟨level_one i,cutoff_one _ _,cutoff_upper h i,debit_prod _ _,(gap_scale h (slot θ i)).small⟩

theorem Stage.pos (s : Stage θ k q d) : 0 < d := by
  have t : 0 < d*q := by rw [s.prod];linarith [s.large]
  exact pos_of_mul_pos_left t (by linarith [s.one])

theorem Stage.min_debit (s : Stage θ k q d) : Real.exp (-k) ≤ d := by
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  exact le_trans (by linarith [s.large,s.prod] : 1 ≤ d*q) (mul_le_mul_of_nonneg_left s.upper s.pos.le)

theorem Stage.max_price (s : Stage θ k q d) : 1/d ≤ Real.exp k := by
  rw [div_le_iff₀ s.pos,mul_comm]
  exact le_trans (by linarith [s.large,s.prod] : 1 ≤ d*q) (mul_le_mul_of_nonneg_left s.upper s.pos.le)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
