module

public import Oka.LaurentAnnulus

/-! Entirety of the positive projection and removal of the pole in the difference of two contour integrals. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology Classical
namespace Oka.Grauert.Laurent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric Complex
variable {r R : ℝ} {f : ℂ → ℂ} {z w : ℂ}


theorem OnPunctured.on_sphere (hf : OnPunctured f) (hr : 0 < R) :
    ContinuousOn f (sphere 0 R) := by
  intro w hw
  exact (hf w (norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hw).symm ▸ hr))).continuousAt.continuousWithinAt

theorem OnPunctured.positive_analytic (hf : OnPunctured f) (z : ℂ) :
    AnalyticAt ℂ (positive f) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards with w
  let R := ‖w‖ + 1
  have hr : ‖w‖ < R := lt_add_one _
  have h0 := (norm_nonneg _).trans_lt hr
  have hne : w ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos h0]
    exact fun hw => hr.ne (mem_sphere_zero_iff_norm.mp hw)
  have h : DifferentiableAt ℂ (contour f R) w :=
    (Complex.hasDerivAt_circleIntegral_sub_inv_smul
      ((hf.on_sphere h0).circleIntegrable h0.le) hne).differentiableAt
  apply (h.const_mul scale⁻¹).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hr)] with y hy
  exact hf.positive_eq hy

theorem contour_sub (hf : ContinuousOn f (sphere 0 R)) (hR : 0 < R)
    (hne : ∀ w ∈ sphere 0 R, w ≠ z) :
    contour f R z - (∮ w in C(0,R), (w - z)⁻¹) * f z =
      ∮ w in C(0,R), dslope f z w := by
  have hk : ContinuousOn (fun w => (w - z)⁻¹) (sphere 0 R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun w hw => sub_ne_zero.mpr (hne w hw)
  have he : EqOn (dslope f z) (fun w => (w-z)⁻¹ • f w - (w-z)⁻¹ • f z) (sphere 0 R) := by
    intro w hw
    exact (show dslope f z w = (w-z)⁻¹ • (f w - f z) from
      Function.update_of_ne (hne w hw) ..).trans (smul_sub _ _ _)
  unfold contour
  rw [← smul_eq_mul,← circleIntegral.integral_smul_const,
    ← circleIntegral.integral_sub,← circleIntegral.integral_congr hR.le he]
  exacts [(hk.smul hf).circleIntegrable hR.le,
    (hk.smul continuousOn_const).circleIntegrable hR.le]

end Oka.Grauert.Laurent
