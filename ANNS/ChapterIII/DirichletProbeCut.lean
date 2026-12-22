module

public import ANNS.ChapterIII.DirichletProbe

/-! # ANNS III.2.176. Cutting a primitive off at infinity produces an exterior density of opposite mass. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

namespace Probe

variable (Q : Probe) (R C : ℝ)

def κ (R : ℝ) : ContDiffBump (0:ℂ) :=
  ⟨|R|+1,|R|+2,by positivity,by linarith⟩

def first (w : ℂ) : ℝ := κ R w * (Q.G w.re - C)

theorem first_smooth : ContDiff ℝ ∞ (Q.first R C) :=
  (κ R).contDiff.mul ((Q.smooth_G.comp reCLM.contDiff).sub contDiff_const)

theorem first_compact : HasCompactSupport (Q.first R C) :=
  (κ R).hasCompactSupport.mul_right

theorem first_zero (h : |R|+2 < ‖w‖) : Q.first R C w = 0 := by
  rw [first,(κ R).zero_of_le_dist (by rw [dist_zero_right]; exact h.le),zero_mul]

theorem first_local (h : ‖w‖ ≤ R) :
    Q.first R C =ᶠ[𝓝 w] fun y => Q.G y.re - C := by
  have hw : w ∈ ball (0:ℂ) (κ R).rIn := by
    rw [mem_ball,dist_zero_right]
    exact (h.trans (le_abs_self R)).trans_lt (lt_add_one _)
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy
  rw [first,(κ R).one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]

def density (w : ℂ) : ℝ := Q.φ w.im * (grad (Q.first R C) w).re

theorem cont_density : Continuous (Q.density R C) :=
  ((Q.bump _).continuous.comp imCLM.continuous).mul (continuous_re.comp
    (continuous_iff_continuousAt.mpr fun _ => (cont_grad (Q.first_smooth R C).contDiffAt).continuousAt))

theorem local_density (h : ‖w‖ ≤ R) : Q.density R C w = Q.q w := by
  rw [density,grad_congr (Q.first_local R C h),q]
  change Q.φ w.im * (grad (Q.G ∘ re - fun _ => C) w).re = _
  have hd : DifferentiableAt ℝ re w := reCLM.differentiableAt
  rw [grad_sub ((Q.dG _).differentiableAt.comp _ hd) (differentiableAt_const C),
    grad_const,sub_zero,grad_real hd (Q.dG _),show grad re w = 1 from
      grad_re (hasDerivAt_id' w)]
  simp [mul_comm]

theorem density_integrable : Integrable (Q.density R C) :=
  product_integrable (u:=Q.φ ∘ im) (v:=fun z => fderiv ℝ (Q.first R C) z 1)
    (fun _ _ => ((Q.bump _).continuous.comp imCLM.continuous).continuousAt)
    (((Q.first_smooth R C).fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const)
    ((Q.first_compact R C).fderiv_apply ℝ 1)

theorem integral_density_zero : (∫ w, Q.density R C w) = 0 := by
  have h := part (u:=Q.φ ∘ im)
    (fun _ _ => ((Q.bump _).contDiff.comp imCLM.contDiff).contDiffAt)
    (Q.first_smooth R C) (Q.first_compact R C) 1
  have he (w : ℂ) : fderiv ℝ (Q.φ ∘ im) w 1 = 0 := by
    rw [eval_grad,grad_real (show DifferentiableAt ℝ im w from imCLM.differentiableAt)
      ((show ContDiff ℝ ∞ Q.φ from (Q.bump _).contDiff).differentiable (by simp) w.im).hasDerivAt,
      show grad im w = -I * 1 from grad_im (hasDerivAt_id' w)]
    simp
  change _ = -∫ w, Q.density R C w at h
  simpa only [he,zero_mul,integral_zero,eq_neg_iff_add_eq_zero,zero_add] using h

def tail : ℂ → ℝ := Q.density R C - Q.q

theorem continuous_tail : Continuous (Q.tail R C) :=
  (Q.cont_density R C).sub Q.smooth.continuous

theorem support_tail : support (Q.tail R C) ⊆ {w : ℂ | R < ‖w‖} :=
  fun _ h => lt_of_not_ge fun he => h (sub_eq_zero.mpr (Q.local_density R C he))

theorem integral_tail : (∫ w, Q.tail R C w) = -(∫ w, Q.q w) := by
  simp only [tail,Pi.sub_apply]
  rw [integral_sub (Q.density_integrable R C) Q.integrable,Q.integral_density_zero,zero_sub]

end Probe

end Planar

end ANNS.ChapterIII.Uniformization
