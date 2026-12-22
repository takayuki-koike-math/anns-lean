module

public import ANNSUedaBridge.QuadraticBrjuno

/-! # ANNS III.3.12. Conjugating the two normalizations without losing the first derivative. -/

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

namespace Quadratic
open SmallCycles
variable {θ : ℝ} {μ c : ℂ} {f g h : ℂ → ℂ} {n : ℕ}

theorem transfer (hc : c ≠ 0) (t : ∀ z : ℂ, g (c*z) = c * f z)
    (u : Linearizing f μ h) :
    Linearizing g μ (fun z => c * h (c⁻¹*z)) := by
  have a : AnalyticAt ℂ (fun z : ℂ => c⁻¹ * z) 0 := by fun_prop
  have b : AnalyticAt ℂ h (c⁻¹ * 0) := by rw [mul_zero];exact u.analytic
  have d := (hasDerivAt_id' (0:ℂ)).const_mul c⁻¹
  have p : HasDerivAt h 1 (c⁻¹ * 0) := by
    rw [mul_zero,← u.first]
    exact u.analytic.differentiableAt.hasDerivAt
  have t₀ : Tendsto (fun z : ℂ => c⁻¹ * z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using a.continuousAt.tendsto
  refine ⟨analyticAt_const.mul (b.comp a),by simp [u.zero],?_,?_⟩
  · simpa [Function.comp_def,hc] using ((p.comp 0 d).const_mul c).deriv
  filter_upwards [t₀.eventually u.equation] with z e
  rw [t,e,mul_left_comm μ]

theorem transfer_iff (hc : c ≠ 0) (t : ∀ z : ℂ, g (c*z) = c * f z) :
    (∃ h, Linearizing f μ h) ↔ ∃ k, Linearizing g μ k := by
  have ti : ∀ z : ℂ, f (c⁻¹*z) = c⁻¹ * g z := by
    intro z
    have v := t (c⁻¹*z)
    rw [mul_inv_cancel_left₀ hc] at v
    rw [v,inv_mul_cancel_left₀ hc]
  exact ⟨fun ⟨_,w⟩ => ⟨_,transfer hc t w⟩,fun ⟨_,w⟩ => ⟨_,transfer (inv_ne_zero hc) ti w⟩⟩

theorem marmi_iff (θ : ℝ) : Linearizable θ ↔ ∃ k, Linearizing (marmi θ) (rot θ) k := by
  have h : rot θ ≠ 0 := norm_ne_zero_iff.mp (by rw [rot_norm]; norm_num)
  apply transfer_iff (div_ne_zero (by norm_num : (-2:ℂ) ≠ 0) h)
  intro z
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact normalize θ z

end Quadratic
end
end ANNS.ChapterIII.Dynamics
