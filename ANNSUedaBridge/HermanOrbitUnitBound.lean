module

public import ANNSUedaBridge.HermanOrbitUnit

/-! # ANNS III.3.11. A summable loss proportional to the step length. -/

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

theorem Quiet.unit_bound (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (x : ℝ) (b : ‖z‖ ≤ H) :
    ‖unitStep V F x z - z‖ ≤ 16*(ε/H)*stride V x := by
  have c := a.height
  have q := a.sec_difference (by linarith) x b
  rw [a.step_diff x z,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul (a.ratio e x) b (norm_nonneg _) (by norm_num))
    q (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

def normalized (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  (F^[n] (stride V 0*z) - (axisPoint V n:ℂ)) / (stride V (axisPoint V n):ℂ)

theorem Quiet.normalize_zero (a : Quiet V F α ε H) (z : ℂ) : normalized V F 0 z = z := by
  have o : axisPoint V 0 = 0 := rfl
  rw [normalized,o,ofReal_zero,sub_zero,iterate_zero_apply,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (a.stride_pos _).ne')]

theorem Quiet.unscale (a : Quiet V F α ε H) (n : ℕ) (z : ℂ) :
    (axisPoint V n:ℂ) + stride V (axisPoint V n) * normalized V F n z =
      F^[n] (stride V 0*z) := by
  rw [normalized,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (a.stride_pos _).ne')]
  abel

theorem Quiet.propagate (a : Quiet V F α ε H) (n : ℕ) (z : ℂ) :
    normalized V F (n+1) z = unitStep V F (axisPoint V n) (normalized V F n z) := by
  rw [unitStep,a.unscale,a.data.real,normalized,axis_step,iterate_succ_apply']

end Herman
end
end ANNS.ChapterIII.Dynamics
