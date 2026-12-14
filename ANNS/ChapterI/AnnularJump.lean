module

public import ANNS.ChapterI.AnnularCauchy

/-! # I.9.1 and Exercise I.6. Cauchy's formula on an annulus -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
namespace ANNS.AnnularCauchy

variable {r R a b : ℝ} {f : ℂ → ℂ} {z : ℂ}

theorem remove_pole (ha : 0 ≤ a) (hf : ContinuousOn f (sphere 0 a)) (hz : ‖z‖ ≠ a) :
    (∮ u in C(0,a),dslope f z u)=
      (∮ u in C(0,a),(u-z)⁻¹ • f u)-f z*(∮ u in C(0,a),(u-z)⁻¹) := by
  have hn (u : ℂ) (hu : u ∈ sphere (0 : ℂ) a) : u ≠ z := by
    rintro rfl
    exact hz (by rwa [mem_sphere,dist_zero_right] at hu)
  have hi : ContinuousOn (fun u : ℂ ↦ (u-z)⁻¹) (sphere (0 : ℂ) a) :=
    (continuous_id'.sub continuous_const).continuousOn.inv₀ fun u hu ↦ sub_ne_zero.mpr (hn _ hu)
  rw [← circleIntegral.integral_const_mul,← circleIntegral.integral_sub
    (show CircleIntegrable (fun u ↦ (u-z)⁻¹ • f u) 0 a from (hi.smul hf).circleIntegrable ha)
    (show CircleIntegrable (fun u ↦ f z*(u-z)⁻¹) 0 a from (continuousOn_const.mul hi).circleIntegrable ha)]
  apply circleIntegral.integral_congr ha
  intro u hu
  simp only [dslope_of_ne _ (hn _ hu),slope_def_field,smul_eq_mul,div_eq_mul_inv]
  ring

theorem outside_zero (ha : 0 ≤ a) (hz : a < ‖z‖) :
    (∮ u in C(0,a),(u-z)⁻¹)=0 := by
  apply DiffContOnCl.circleIntegral_eq_zero ha
  have hd : DifferentiableOn ℂ (fun u : ℂ ↦ (u-z)⁻¹) (closedBall (0 : ℂ) a) := by
    intro u hu
    have hn : u-z ≠ 0 := sub_ne_zero.mpr (by
      rintro rfl
      rw [mem_closedBall,dist_zero_right] at hu
      exact not_le.mpr hz hu)
    exact ((differentiableAt_id.sub_const z).inv hn).differentiableWithinAt
  exact ⟨hd.mono ball_subset_closedBall,hd.continuousOn.mono closure_ball_subset_closedBall⟩

/-- The auxiliary divided difference has no singularity at z, so one application
of Cauchy–Goursat to it proves the jump across the pole. -/
theorem jump (hr : 0<r) (hf : DifferentiableOn ℂ f (annulus r R))
    (ha : a ∈ Ioo r R) (hb : b ∈ Ioo r R) (hz : a < ‖z‖) (hz' : ‖z‖ < b) :
    cauchy f b z - cauchy f a z=f z := by
  have hm : z ∈ annulus r R := ⟨ha.1.trans hz,hz'.trans hb.2⟩
  have hg := (Complex.differentiableOn_dslope ((annulus_open _ _).mem_nhds hm)).mpr hf
  have he := contour_move hr hg ha hb (hz.trans hz').le
  have hi : z ∈ ball (0 : ℂ) b := by rwa [mem_ball,dist_zero_right]
  rw [remove_pole (hr.trans hb.1).le (circle_continuous hf hb) hz'.ne,
    remove_pole (hr.trans ha.1).le (circle_continuous hf ha) hz.ne',
    circleIntegral.integral_sub_inv_of_mem_ball hi,outside_zero (hr.trans ha.1).le hz,
    mul_zero,sub_zero] at he
  unfold cauchy
  rw [← he,← mul_sub,sub_sub_cancel,mul_comm (f z),inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

end ANNS.AnnularCauchy
