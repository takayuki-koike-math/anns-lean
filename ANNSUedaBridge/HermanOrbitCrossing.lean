module

public import ANNSUedaBridge.HermanOrbitReal

/-! # ANNS III.3.11. The first integer crossing is pinned down by the translation number. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {α ε H r s t x y d M : ℝ} {n m k : ℕ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ} {z w : ℂ}

theorem Quiet.digit_lt (a : Quiet V F α ε H) : (digit α:ℝ) * α < 1 := by
  have h : (digit α:ℝ) < α⁻¹ :=
    (Nat.floor_le (inv_pos.mpr a.pos).le).lt_of_ne (a.irrational.inv.ne_nat _).symm
  exact (mul_lt_mul_of_pos_right h a.pos).trans_eq (inv_mul_cancel₀ a.pos.ne')

theorem Quiet.digit_ge (a : Quiet V F α ε H) : 1 < ((digit α:ℝ)+1) * α :=
  (inv_mul_cancel₀ a.pos.ne').symm.trans_lt
    (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one α⁻¹) a.pos)

theorem Quiet.before (a : Quiet V F α ε H) : axisPoint V (digit α) < 1 := by
  have b : (((V:CircleDeg1Lift)^digit α).translationNumber) < ((1:ℤ):ℝ) := by
    rw [translationNumber_pow,a.data.number,Int.cast_one]
    exact a.digit_lt
  simpa [axisPoint] using map_lt_of_translationNumber_lt_int _ b 0

theorem Quiet.after (a : Quiet V F α ε H) : 1 < axisPoint V (digit α + 1) := by
  have b : ((1:ℤ):ℝ) < (((V:CircleDeg1Lift)^(digit α+1)).translationNumber) := by
    rw [translationNumber_pow,a.data.number,Int.cast_one,Nat.cast_succ]
    exact a.digit_ge
  simpa [axisPoint] using lt_map_of_int_lt_translationNumber _ b 0

theorem Quiet.in_unit (a : Quiet V F α ε H) (l : n ≤ digit α) :
    axisPoint V n ∈ Ico 0 1 :=
  ⟨a.axis_increases.monotone (Nat.zero_le _),(a.axis_increases.monotone l).trans_lt a.before⟩

theorem Quiet.last_stride (a : Quiet V F α ε H) :
    1 - axisPoint V (digit α) < stride V (axisPoint V (digit α)) := by
  have b := a.after
  rw [axis_stride] at b
  linarith

end Herman
end
end ANNS.ChapterIII.Dynamics
