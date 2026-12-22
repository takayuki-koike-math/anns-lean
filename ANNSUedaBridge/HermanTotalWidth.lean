module

public import ANNSUedaBridge.HermanHierarchy
public import ANNSUedaBridge.CircleBrjunoWidth

/-! # ANNS III.3.11. Total strip loss as a function of the Gauss sum. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

theorem inverse_root_sum (h : Irrational θ) :
    ∑' n, (Real.sqrt (denoms θ n))⁻¹ ≤ 12 := by
  have l : (5/6:ℝ) < 1 := by norm_num
  have a : (0:ℝ) ≤ 5/6 := by norm_num
  apply ((root_summable h).tsum_le_tsum (inverse_root h)
    ((summable_geometric_of_lt_one a l).mul_left 2)).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one a l]
  norm_num

theorem gauge_nonneg (h : Irrational θ) : 0 ≤ Herman.phi θ := tsum_nonneg (term_nonneg h)

theorem weights_by_phi (h : Irrational θ) (b : IsBrjuno θ) :
    ∑' n, weight (denoms θ) n ≤ 2 * Herman.phi θ + 36 := by
  have a := (Herman.direct h b).mul_left 2
  have s := (root_summable h).mul_left (Real.log 2 + 2)
  have m : Summable (weight (denoms θ)) := (isBrjuno_iff θ).mp b
  apply (m.tsum_le_tsum (weight_estimate h) (a.add s)).trans
  rw [a.tsum_add s,tsum_mul_left,tsum_mul_left,Herman.phi]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (inverse_root_sum h)
    (by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)] : 0 ≤ Real.log 2 + 2)).trans
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem reserve_by_phi (h : Irrational θ) (b : IsBrjuno θ) :
    reserve θ 0 ≤ 384 * Herman.phi θ + 6912 := by
  rw [reserve]
  simp only [Nat.add_zero]
  apply (debit_summable h b).tsum_le_of_sum_le
  intro s
  unfold debit
  rw [← Finset.mul_sum]
  linarith only [sum_div h b s,weights_by_phi h b]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
