module

public import ANNSUedaBridge.HermanOrbitScales

/-! # ANNS III.3.11. Bound the gap at each point without a positive lower bound proportional to the angle. -/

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

theorem Quiet.forward (a : Quiet V F α ε H) (x : ℝ) : x < (V:CircleDeg1Lift) x := by
  have p : ((0:ℤ):ℝ) < (V:CircleDeg1Lift).translationNumber := by
    rw [a.data.number,Int.cast_zero]
    exact a.pos
  simpa using lt_map_of_int_lt_translationNumber _ p x

theorem Quiet.stride_pos (a : Quiet V F α ε H) (x : ℝ) : 0 < stride V x :=
  sub_pos.mpr (a.forward x)

theorem Quiet.axis_increases (a : Quiet V F α ε H) : StrictMono (axisPoint V) :=
  strictMono_nat_of_lt_succ fun n => by rw [axis_step]; exact a.forward _

theorem Quiet.stride_error (a : Quiet V F α ε H) (x : ℝ) : |stride V x - α| ≤ ε/H^3 := by
  have h := a.close _ (real_mem a.data.pos.le x)
  rw [a.data.real,← ofReal_add,← ofReal_sub,norm_real,Real.norm_eq_abs] at h
  rwa [stride,sub_sub]

theorem Quiet.stride_bound (a : Quiet V F α ε H) (x : ℝ) : stride V x ≤ α + ε/H^3 :=
  by linarith [(abs_le.mp (a.stride_error x)).2]

theorem Quiet.stride_small (a : Quiet V F α ε H) (e : ε ≤ 1) (x : ℝ) : stride V x ≤ 2 :=
  by linarith [a.stride_bound x,a.small,a.rate_one e]

theorem Quiet.footprint (a : Quiet V F α ε H) (e : ε ≤ 1) (x : ℝ) :
    stride V x * H ≤ α*H + 1 := by
  linarith [mul_le_mul_of_nonneg_right (a.stride_bound x) a.height.le,a.rate_height e]

theorem Quiet.motion_axis (a : Quiet V F α ε H) (x : ℝ) :
    motion F α x = (stride V x : ℂ) - α := by
  rw [motion,a.data.real,stride,ofReal_sub]
  ring

end Herman
end
end ANNS.ChapterIII.Dynamics
