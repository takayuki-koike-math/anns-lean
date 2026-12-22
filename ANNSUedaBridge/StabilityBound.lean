module

public import ANNSUedaBridge.StabilityIrrational

/-! # ANNS III.3.11. The uniform bound two from the maximum on a compact disk. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

theorem Disc.bound (a : Disc α r h) (hz : z ∈ ball (0:ℂ) r) : ‖h z‖ ≤ 2 := by
  let S := closedBall (0:ℂ) ‖z‖
  have l : S ⊆ ball (0:ℂ) r := closedBall_subset_ball (mem_ball_zero_iff.mp hz)
  have q : z ∈ S := mem_closedBall_zero_iff.mpr le_rfl
  obtain ⟨w,hw,v⟩ := (isCompact_closedBall (0:ℂ) ‖z‖).exists_isMaxOn ⟨z,q⟩
    (a.hol.continuousOn.norm.mono l)
  have t : rot α * w ∈ S := by
    rw [mem_closedBall_zero_iff,unit_norm (rot_norm α)]
    exact mem_closedBall_zero_iff.mp hw
  have b : ‖h (rot α*w)‖ ≤ ‖h w‖ := v t
  rw [← a.equation (l hw),Quadratic.family] at b
  have p := norm_sub_le (rot α * h w + h w ^ 2) (rot α * h w)
  rw [add_sub_cancel_left,norm_pow,unit_norm (rot_norm α) (h w)] at p
  apply (show ‖h z‖ ≤ ‖h w‖ from v q).trans
  nlinarith

theorem Disc.ray (a : Disc α r h) (hz : z ∈ ball (0:ℂ) r) :
    DiffContOnCl ℂ (fun w : ℂ => h (w*z)) (ball 0 1) := by
  have b : AnalyticOnNhd ℂ (fun w : ℂ => h (w*z)) inside := by
    intro w hw
    have e : ‖w*z‖ < r := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hw).trans_lt (mem_ball_zero_iff.mp hz)
    exact (a.hol _ (mem_ball_zero_iff.mpr e)).comp
      (f:=fun w : ℂ => w*z) (analyticAt_id.mul analyticAt_const)
  exact ⟨b.differentiableOn.mono ball_inside,by
    rw [closure_ball _ one_ne_zero,← inside_ball];exact b.continuousOn⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
