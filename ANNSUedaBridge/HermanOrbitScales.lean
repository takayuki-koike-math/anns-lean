module

public import ANNSUedaBridge.HermanReserveCriterion

/-! # ANNS III.3.11. Real displacement and the scale for a normalized complex orbit. -/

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

def stride (V : CircleDeg1Liftˣ) (x : ℝ) := (V:CircleDeg1Lift) x - x
def axisPoint (V : CircleDeg1Liftˣ) (n : ℕ) := ((V:CircleDeg1Lift)^n) 0
def digit (α : ℝ) := ⌊α⁻¹⌋₊

theorem stride_one (V : CircleDeg1Liftˣ) (x : ℝ) : stride V (x+1) = stride V x := by
  rw [stride,map_add_one,stride]
  abel

theorem axis_step (V : CircleDeg1Liftˣ) (n : ℕ) :
    axisPoint V (n+1) = (V:CircleDeg1Lift) (axisPoint V n) := by
  rw [axisPoint,pow_succ',CircleDeg1Lift.mul_apply,axisPoint]

theorem axis_stride (V : CircleDeg1Liftˣ) (n : ℕ) :
    axisPoint V (n+1) = axisPoint V n + stride V (axisPoint V n) := by
  rw [axis_step,stride]
  abel

theorem Quiet.one (a : Quiet V F α ε H) : 1 ≤ H := by linarith [a.tall]
theorem Quiet.height (a : Quiet V F α ε H) : 0 < H := zero_lt_one.trans_le a.one
theorem Quiet.rate (a : Quiet V F α ε H) : 0 < ε/H^3 :=
  div_pos a.tolerance (pow_pos a.height _)

theorem Quiet.rate_one (a : Quiet V F α ε H) (e : ε ≤ 1) : ε/H^3 ≤ 1 := by
  exact (div_le_self a.tolerance.le (one_le_pow₀ a.one)).trans e

theorem Quiet.rate_height (a : Quiet V F α ε H) (e : ε ≤ 1) : ε/H^3 * H ≤ 1 := by
  have p := a.height
  rw [show ε/H^3 * H = ε/H^2 by field_simp]
  exact (div_le_self a.tolerance.le (one_le_pow₀ a.one)).trans e

end Herman
end
end ANNS.ChapterIII.Dynamics
