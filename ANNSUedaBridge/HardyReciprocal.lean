module

public import ANNSUedaBridge.HardyNormalized

/-! # ANNS III.3.13. Taking the reciprocal of the derivative near the identity. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℂ → ℂ} {p : Schroeder.Series}

def reciprocal (z : ℂ) := (1+z)⁻¹

theorem analytic_reciprocal : AnalyticAt ℂ reciprocal 0 :=
  (analyticAt_const.add analyticAt_id).inv (by simp)

def recSeries : Schroeder.Series := analytic_reciprocal.choose

theorem rec_spec : HasFPowerSeriesAt reciprocal recSeries 0 := analytic_reciprocal.choose_spec

/-- The nonconstant part of h', regarded as an element of order 1. -/
def excess : H →L[ℂ] H :=
  (lower (show 1 ≤ 3 by decide)).comp ((primitive 2).comp (primitive 1))

def invSlope (a : H) := substitute (show 0 < 1 by decide) recSeries (excess a)

@[simp] theorem invSlope_zero : invSlope 0 = unit := by
  rw [invSlope,map_zero,substitute_zero _ rec_spec]
  simp [reciprocal]

theorem invSlope_analytic : AnalyticAt ℂ invSlope 0 := by
  have t := substitute_analytic (show 0 < 1 by decide) rec_spec.radius_pos
  exact (show AnalyticAt ℂ (substitute (show 0 < 1 by decide) recSeries)
    (excess 0) by rwa [map_zero]).comp (excess.analyticAt _)

theorem invSlope_eq : ∀ᶠ a : H in 𝓝 0, ∀ᶠ z in 𝓝 (0:ℂ),
    realize 1 (invSlope a) z = (deriv (chart a) z)⁻¹ := by
  have t : Tendsto excess (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using excess.continuous.continuousAt (x:=0) |>.tendsto
  filter_upwards [t.eventually (substitute_eq (show 0 < 1 by decide) rec_spec)] with a e
  filter_upwards [small,e,chart_first a,slope_formula a] with z hz v u r
  rw [invSlope,v,Function.comp_apply,u,r,reciprocal,← ev_apply _ _ hz,excess,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ev_lower,ev_apply]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
