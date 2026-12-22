module

public import ANNSUedaBridge.HermanOrbitCrossing

/-! # ANNS III.3.11. First divided differences on disks around the real axis. -/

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

theorem Quiet.disk (_a : Quiet V F α ε H) (x : ℝ) :
    ball (x:ℂ) (α*H+5) ⊆ band (α*H+10) :=
  ball_subset_closedBall.trans (buffer (real_mem le_rfl x) (by linarith))

theorem Quiet.disk_hol (a : Quiet V F α ε H) (x : ℝ) :
    AnalyticOnNhd ℂ (motion F α) (ball x (α*H+5)) :=
  a.data.hol_motion.mono (a.disk x)

theorem Quiet.disk_slope (a : Quiet V F α ε H) (x : ℝ) (hz : z ∈ ball (x:ℂ) (α*H+5)) :
    ‖dslope (motion F α) (x:ℂ) z‖ ≤ 2*(ε/H^3) :=
  (slope_bound (a.disk_hol x) (fun _ h => a.close _ (a.disk x h)) hz).trans
    (div_le_self (by linarith [a.rate]) (by linarith [mul_pos a.pos a.height]))

theorem Quiet.increment (a : Quiet V F α ε H) (x : ℝ)
    (hz : z ∈ ball (x:ℂ) (α*H+5)) :
    ‖motion F α z - motion F α x‖ ≤ 2*(ε/H^3)*‖z-x‖ := by
  rw [← sub_smul_dslope,smul_eq_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (a.disk_slope x hz) (norm_nonneg _)

theorem Quiet.real_diff (a : Quiet V F α ε H) (l : |y-x| ≤ 2) :
    |stride V y - stride V x| ≤ 2*(ε/H^3)*|y-x| := by
  have u : (y:ℂ) ∈ ball (x:ℂ) (α*H+5) := by
    rw [mem_ball,dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs]
    linarith [mul_pos a.pos a.height]
  have b := a.increment x u
  rwa [a.motion_axis,a.motion_axis,sub_sub_sub_cancel_right,← ofReal_sub,← ofReal_sub,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at b

end Herman
end
end ANNS.ChapterIII.Dynamics
