module

public import ANNSUedaBridge.HermanReserveWindow

/-! # ANNS III.3.11. In the exponential regime the rescaled height is small in the original coordinate. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {α β ε H : ℝ} {z : ℂ}

structure LowWidth (α C r s : ℝ) : Prop where
  pos : 0 < α
  small : α < 1
  cost : 256 ≤ C
  large : 4*C ≤ r
  start : r ≤ Real.log α⁻¹ + C
  next : s = Real.exp (r/C)

theorem LowWidth.lower (a : LowWidth α C r s) : 16 ≤ r ∧ 1 ≤ s := by
  have j : 16 ≤ r := by linarith [a.large,a.cost]
  rw [a.next]
  exact ⟨j,Real.one_le_exp_iff.mpr (div_nonneg (by linarith) (by linarith [a.cost]))⟩

theorem LowWidth.growth (a : LowWidth α C r s) :
    Growth C (Real.log α⁻¹) r s := by
  have o : 1 ≤ C := by linarith [a.cost]
  apply Growth.of_low o a.start
  rw [← a.next]
  exact le_mul_of_one_le_left (zero_le_one.trans a.lower.2) o

theorem LowWidth.price (a : LowWidth α C r s) : r/C ≤ r/4 := by
  exact div_le_div_of_nonneg_left (by linarith [a.lower.1]) (by norm_num) (by linarith [a.cost])

theorem LowWidth.small_scale (a : LowWidth α C r s) : 256*(α*s) ≤ 1 := by
  have j : C + r/C ≤ Real.log α⁻¹ := by linarith [a.price,a.large,a.start,a.cost]
  have b := Real.exp_le_exp.mpr j
  rw [Real.exp_add,← a.next,Real.exp_log (inv_pos.mpr a.pos)] at b
  have u : 256 * s ≤ α⁻¹ :=
    (mul_le_mul_of_nonneg_right (by linarith [a.cost,Real.add_one_le_exp C] :
      256 ≤ Real.exp C) (zero_le_one.trans a.lower.2)).trans b
  rw [← mul_assoc,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right u a.pos.le).trans_eq (inv_mul_cancel₀ a.pos.ne')

end Herman
end
end ANNS.ChapterIII.Dynamics
