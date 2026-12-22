module

public import ANNSUedaBridge.HermanEstimate

/-! # ANNS III.3.13. Exact pullback on the chosen scale, for all germs in a common neighborhood. -/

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

variable {δ : ℂ} {r : ℝ} {U : Set H} {T : H → H}

theorem rhs_formula (hp : HasFPowerSeriesAt (S f) p 0) (b : H) :
    ∀ᶠ (u : Params) in 𝓝 ((0:ℂ),b), ∀ᶠ z in 𝓝 (0:ℂ),
      realize 3 (rhs p u) z =
        (u.1^2*S f (u.1*realize 4 u.2 z)) * deriv (realize 4 u.2) z ^ 2 := by
  have e : Tendsto arg (𝓝 ((0:ℂ),b)) (𝓝 0) := by
    simpa only [arg_zero] using (strict_arg b).choose_spec.continuousAt.tendsto
  filter_upwards [e.eventually (substitute_eq (show 0 < 3 by decide) hp)] with u t
  filter_upwards [small,t,deriv_realize 3 u.2] with z hz v d
  have w : realize 3 (arg u) z = u.1 * realize 4 u.2 z := by
    rw [← ev_apply _ _ hz,arg,map_smul,ev_lower,ev_apply,smul_eq_mul]
  rw [comp_apply,w] at v
  change realize 3 (u.1^2 • mul (show 0 < 3 by decide)
    (substitute (show 0 < 3 by decide) p (arg u))
    (mul (show 0 < 3 by decide) (differentiate 3 u.2) (differentiate 3 u.2))) z = _
  rw [← ev_apply _ _ hz,map_smul,ev_mul,ev_mul,ev_apply,ev_apply,smul_eq_mul,v,d,pow_two,mul_assoc]
  ring

theorem pullback (h : Regular f 0) (hp : HasFPowerSeriesAt (S f) p 0) (b : H) :
    ∀ᶠ (u : Params) in 𝓝 ((0:ℂ),b), u.1 ≠ 0 → realize 4 u.2 0 = 0 →
      realize 3 (rhs p u) =ᶠ[𝓝 0] pull (scale u.1 f) (realize 4 u.2) := by
  filter_upwards [rhs_formula hp b] with u v
  intro d k
  have t : Tendsto (realize 4 u.2) (𝓝 0) (𝓝 0) := by
      simpa only [k] using (series 4 u.2).analyticAt.continuousAt.tendsto
  filter_upwards [v,t.eventually (scale_eq h d)] with z y r
  rw [y,pull,r]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
