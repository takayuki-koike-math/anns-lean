module

public import Oka.LaurentPositive

/-! The difference of the large and small circles recovers the value of the holomorphic function. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology Classical
namespace Oka.Grauert.Laurent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric Complex
variable {r R : ℝ} {f : ℂ → ℂ} {z w : ℂ}


theorem exterior_kernel (hr : 0 < r) (hz : r < ‖z‖) :
    (∮ w in C(0,r), (w-z)⁻¹) = 0 := by
  have h (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) :
      DifferentiableAt ℂ (fun y => (y-z)⁻¹) w := by
    apply (differentiableAt_id.sub_const _).inv
    apply sub_ne_zero.mpr
    intro he
    exact hz.not_ge (he ▸ mem_closedBall_zero_iff.mp hw)
  apply circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
  · exact fun w hw => (h w hw).continuousAt.continuousWithinAt
  · exact fun w hw => h w (ball_subset_closedBall hw.1)

theorem OnPunctured.jump (hf : OnPunctured f) (hr : 0 < r)
    (hz : r < ‖z‖) (hR : ‖z‖ < R) :
    contour f R z - contour f r z = scale * f z := by
  have h0 := hr.trans (hz.trans hR)
  have e := annular (g := dslope f z) hr (hz.trans hR).le fun w hw _ =>
    (hf w (norm_pos_iff.mp (hr.trans_le hw))).dslope z
  rw [← contour_sub (hf.on_sphere h0) h0 (z := z) (fun w hw he =>
      hR.ne (he ▸ mem_sphere_zero_iff_norm.mp hw)),
    ← contour_sub (hf.on_sphere hr) hr (z := z) (fun w hw he =>
      hz.ne' (he ▸ mem_sphere_zero_iff_norm.mp hw)),
    exterior_kernel hr hz,zero_mul,sub_zero,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hR)] at e
  exact (sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _)))

theorem OnPunctured.residual (hf : OnPunctured f) (hr : 0 < r)
    (hz : r < ‖z‖) :
    f z - positive f z = - (scale⁻¹ * contour f r z) := by
  have hk : scale ≠ 0 := by
    unfold scale
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have he := congrArg (fun w => scale⁻¹ * w) (hf.jump hr hz (lt_add_one _))
  rw [mul_sub,inv_mul_cancel_left₀ hk] at he
  exact (congrArg (· - positive f z) he.symm).trans (by unfold positive; ring)

end Oka.Grauert.Laurent
