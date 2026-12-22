module

public import ANNSUedaBridge.SchwarzianChange

/-! # ANNS III.3.13. Explicit removal of the quadratic coefficient. -/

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

namespace Schwarzian
variable {f g h u v : ℂ → ℂ} {x z μ : ℂ} {n : ℕ}

theorem remove (p : AnalyticAt ℂ f 0) (p₀ : f 0 = 0) (p₁ : deriv f 0 = μ)
    (w : μ^2 - μ ≠ 0) :
    ∃ (g : ℂ → ℂ) (b : ℂ), Jet g μ ∧ changeBy b ∘ g =ᶠ[𝓝 0] f ∘ changeBy b := by
  let b := deriv (deriv f) 0 / (μ^2-μ)
  have h : b * (μ^2-μ) = deriv (deriv f) 0 := div_mul_cancel₀ _ w
  obtain ⟨g,q,q₀,t⟩ := transport p p₀ b
  have a : AnalyticAt ℂ f (changeBy b 0) := by rwa [change_zero]
  have e := t.deriv_eq
  rw [deriv_comp _ (change_analytic b).differentiableAt q.differentiableAt,
    deriv_comp _ a.differentiableAt (change_analytic b).differentiableAt,q₀,
    change_tangent,one_mul,change_zero,mul_one,p₁] at e
  refine ⟨g,b,⟨q,q₀,e,?_⟩,t⟩
  have t' := t.deriv.deriv_eq
  rw [second_comp (change_analytic b) q,second_comp a (change_analytic b),q₀,
    change_second,change_tangent,e,change_zero,p₁] at t'
  linear_combination t' - h

theorem transfer {b : ℂ} (t : changeBy b ∘ g =ᶠ[𝓝 0] f ∘ changeBy b)
    (w : Linearizing g μ h) : Linearizing f μ (changeBy b ∘ h) := by
  refine ⟨(change_analytic b).comp w.analytic,by simp [w.zero],?_,?_⟩
  · rw [deriv_comp _ (change_analytic b).differentiableAt w.analytic.differentiableAt,
      w.zero,change_tangent,w.first,one_mul]
  have u : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [w.zero] using w.analytic.continuousAt.tendsto
  filter_upwards [u.eventually t,w.equation] with x e r
  exact e.symm.trans (congrArg _ r)

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
