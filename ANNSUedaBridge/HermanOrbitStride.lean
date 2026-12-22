module

public import ANNSUedaBridge.HermanOrbitSlope

/-! # ANNS III.3.11. Distortion of real step lengths and of the last crossing interval. -/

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

theorem Quiet.rate_le (a : Quiet V F α ε H) : ε/H^3 ≤ ε :=
  div_le_self a.tolerance.le (one_le_pow₀ a.one)

theorem Quiet.stride_dist (a : Quiet V F α ε H) (e : ε ≤ 1)
    (l : |y-x| ≤ stride V x) :
    |stride V y - stride V x| ≤ 2*(ε/H^3)*stride V x :=
  (a.real_diff (l.trans (a.stride_small e x))).trans
    (mul_le_mul_of_nonneg_left l (by linarith [a.rate]))

theorem Quiet.stride_lower (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (l : |y-x| ≤ stride V x) :
    stride V x ≤ 2*stride V y := by
  have b := (abs_le.mp (a.stride_dist (by linarith) l)).1
  linarith [mul_le_mul_of_nonneg_right (a.rate_le.trans e) (a.stride_pos x).le]

theorem Quiet.next_lower (a : Quiet V F α ε H) (e : ε ≤ 1/4) (x : ℝ) :
    stride V x ≤ 2*stride V ((V:CircleDeg1Lift) x) :=
  a.stride_lower e (le_of_eq (abs_of_pos (a.stride_pos x)))

theorem Quiet.endpoint (a : Quiet V F α ε H) (e : ε ≤ 1/4) :
    stride V (axisPoint V (digit α)) ≤ 2 * stride V 0 := by
  rw [← stride_one V 0,zero_add]
  exact a.stride_lower e (by rw [abs_of_pos (sub_pos.mpr a.before)]; exact a.last_stride.le)

theorem Quiet.endpoint_diff (a : Quiet V F α ε H) (e : ε ≤ 1/4) :
    |stride V (axisPoint V (digit α)) - stride V 0| ≤ 4*(ε/H^3)*stride V 0 := by
  rw [abs_sub_comm]
  have k : |1-axisPoint V (digit α)| ≤ stride V (axisPoint V (digit α)) := by
    rw [abs_of_pos (sub_pos.mpr a.before)]
    exact a.last_stride.le
  have d := a.stride_dist (by linarith) k
  rw [show stride V 1 = stride V 0 by simpa using stride_one V 0] at d
  linarith [mul_le_mul_of_nonneg_left (a.endpoint e) a.rate.le]

end Herman
end
end ANNS.ChapterIII.Dynamics
