module

public import ANNSUedaBridge.HardySubstitution

/-! # ANNS III.3.13. Matching the substitution operator with composition of analytic germs. -/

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

theorem substitute_eq (hs : 0 < s) (hp : HasFPowerSeriesAt f p 0) :
    ∀ᶠ a : H in 𝓝 0, realize s (substitute hs p a) =ᶠ[𝓝 0] f ∘ realize s a := by
  have t := ((replacement hs p).hasFPowerSeriesOnBall (radius hs hp.radius_pos)).hasFPowerSeriesAt
  have e := t.eventually_hasSum
  have w := hp.eventually_hasSum
  simp only [zero_add] at e w
  have z₀ : ‖(0:ℂ)‖ < 1 := by simp
  have l : Tendsto (ev s z₀) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (ev s z₀).continuous.continuousAt (x:=0) |>.tendsto
  filter_upwards [e,l.eventually w.eventually_nhds] with a ha hb
  have u : Tendsto (realize s a) (𝓝 0) (𝓝 (ev s z₀ a)) :=
    (series s a).analyticAt.continuousAt.tendsto
  filter_upwards [small,u.eventually hb] with z hz ht
  have r := (ev s hz).hasSum ha
  apply r.unique
  refine ht.congr_fun ?_
  intro n
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,replacement,
    smul_apply,map_smul,ev_power,smul_eq_mul,smul_eq_mul,
    ev_apply,mul_comm]

theorem substitute_zero (hs : 0 < s) (hp : HasFPowerSeriesAt f p 0) :
    substitute hs p 0 = f 0 • unit := by
  refine faithful (s:=s) ?_
  filter_upwards [small,(substitute_eq hs hp).self_of_nhds] with z hz t
  rw [t,Function.comp_apply,← ev_apply s 0 hz,map_zero,← ev_apply s _ hz,
    map_smul,ev_unit,smul_eq_mul,mul_one]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
