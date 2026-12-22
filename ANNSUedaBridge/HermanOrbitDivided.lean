module

public import ANNSUedaBridge.HermanOrbitStride

/-! # ANNS III.3.11. Second divided difference at a complex perturbation of a real step. -/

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

theorem Quiet.disc_point (a : Quiet V F α ε H) (e : ε ≤ 1)
    (x : ℝ) (b : ‖z‖ ≤ H) : (x:ℂ)+stride V x*z ∈ ball (x:ℂ) (α*H+5) := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos (a.stride_pos x)]
  linarith [a.footprint e x,mul_le_mul_of_nonneg_left b (a.stride_pos x).le]

theorem Quiet.dslope_inc (a : Quiet V F α ε H) (x : ℝ)
    (hz : z ∈ ball (x:ℂ) (α*H+5)) :
    ‖dslope (motion F α) x z - deriv (motion F α) (x:ℂ)‖ ≤ 4*(ε/H^3)*‖z-x‖ := by
  let U := dslope (motion F α) (x:ℂ)
  have h : AnalyticOnNhd ℂ U (ball x (α*H+5)) := fun _ h => (a.disk_hol x _ h).dslope _
  have t : ‖dslope U x z‖ ≤ 4*(ε/H^3) := by
    apply (slope_bound h (fun _ l => a.disk_slope x l) hz).trans
    apply (div_le_self (by linarith [a.rate]) (by linarith [mul_pos a.pos a.height])).trans
    exact le_of_eq (by ring)
  change ‖U z - _‖ ≤ _
  rw [show deriv (motion F α) (x:ℂ) = U x from (dslope_same _ _).symm,
    ← sub_smul_dslope,smul_eq_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right t (norm_nonneg _)

end Herman
end
end ANNS.ChapterIII.Dynamics
