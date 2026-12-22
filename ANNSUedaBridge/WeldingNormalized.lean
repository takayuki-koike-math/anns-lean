module

public import ANNSUedaBridge.WeldingScaling

/-! # ANNS III.3.11. The normalized coordinate of a smooth quadratic Siegel disc. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {θ : ℝ}

def scale (r : ℝ) (z : ℂ) := (r:ℂ)*z

theorem scale_norm (hr : 0 < r) (z : ℂ) : ‖scale r z‖ = r*‖z‖ := by
  rw [scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]

theorem scale_rim (hr : 0 < r) (hx : x ∈ rim) : ‖scale r x‖ = r := by
  rw [scale_norm hr,show ‖x‖ = 1 from hx,mul_one]

theorem scale_open (hr : 0 < r) : MapsTo (scale r) (ball 0 1) (ball 0 r) := by
  intro x hx
  rw [mem_ball_zero_iff,scale_norm hr]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hx)

theorem scale_closed (hr : 0 < r) :
    MapsTo (scale r) (closedBall 0 1) (closedBall 0 r) := by
  intro x hx
  rw [mem_closedBall_zero_iff,scale_norm hr]
  exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)

theorem scale_diff (hr : 0 < r) (p : DiffContOnCl ℂ f (ball 0 r)) :
    DiffContOnCl ℂ (f ∘ scale r) (ball 0 1) := by
  have s : Differentiable ℂ (scale r) := (dilate (r:ℂ)).differentiable
  refine ⟨p.differentiableOn.comp s.differentiableOn (scale_open hr),?_⟩
  have a := p.continuousOn
  rw [closure_ball _ hr.ne'] at a
  rw [closure_ball _ one_ne_zero]
  exact a.comp s.continuous.continuousOn (scale_closed hr)

theorem scale_first (r : ℝ) (h : Linearizing P μ f) :
    deriv (f ∘ scale r) 0 = (r:ℂ) := by
  have d : HasDerivAt f 1 ((r:ℂ)*0) := by
    rw [mul_zero,← h.first]; exact h.analytic.hasStrictDerivAt.hasDerivAt
  simpa only [one_mul,mul_one] using! (d.comp 0 ((hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ))).deriv

theorem scale_equation (r : ℝ) (h : Linearizing P μ f) :
    P ∘ (f ∘ scale r) =ᶠ[𝓝 0] (f ∘ scale r) ∘ rotBy μ := by
  have a : Tendsto (scale r) (𝓝 0) (𝓝 0) := by
    have t : Continuous (scale r) := (dilate (r:ℂ)).continuous
    simpa only [scale,mul_zero] using (t.continuousAt (x:=0)).tendsto
  filter_upwards [a.eventually h.equation] with z hz
  rw [comp_apply,comp_apply,hz,comp_apply,comp_apply]
  congr 1
  unfold scale rotBy
  ring

end Welding
end
end ANNS.ChapterIII.Dynamics
