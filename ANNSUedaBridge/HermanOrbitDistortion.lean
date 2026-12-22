module

public import ANNSUedaBridge.HermanOrbitUnitBound

/-! # ANNS III.3.11. The total loss is bounded by the length of the segment already traversed. -/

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

theorem Quiet.accumulated (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (b : ‖z‖ ≤ H-10) (l : n ≤ digit α) :
    ‖normalized V F n z - z‖ ≤ 16*(ε/H)*axisPoint V n := by
  have p := a.height
  have j : 0 < ε/H := div_pos a.tolerance p
  have u : 16*(ε/H) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith [a.tall]
  induction n with
  | zero =>
    rw [a.normalize_zero,sub_self,norm_zero,show axisPoint V 0 = 0 from rfl,mul_zero]
  | succ n ih =>
    have v := Nat.le_of_succ_le l
    have t := ih v
    have m : ‖normalized V F n z‖ ≤ H := by
      have c := mul_le_mul_of_nonneg_left (a.in_unit v).2.le
        (show 0 ≤ 16*(ε/H) by positivity)
      linarith [norm_le_norm_sub_add (normalized V F n z) z]
    rw [a.propagate,axis_stride,mul_add,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (normalized V F n z) _).trans
      (add_le_add (a.unit_bound e _ m) t)

theorem Quiet.normal_bound (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (b : ‖z‖ ≤ H-10) (l : n ≤ digit α) :
    ‖normalized V F n z - z‖ ≤ 16*(ε/H) := by
  have j := div_pos a.tolerance a.height
  exact (a.accumulated e b l).trans
    (mul_le_of_le_one_right (by positivity) (a.in_unit l).2.le)

theorem Quiet.stay (a : Quiet V F α ε H) (e : ε ≤ 1/4)
    (b : ‖z‖ ≤ H-10) (l : n ≤ digit α) :
    ‖normalized V F n z‖ ≤ H := by
  have u : 16*(ε/H) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ a.height]
    linarith [a.tall]
  linarith [a.normal_bound e b l,norm_le_norm_sub_add (normalized V F n z) z]

end Herman
end
end ANNS.ChapterIII.Dynamics
