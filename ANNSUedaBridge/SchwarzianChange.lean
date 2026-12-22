module

public import ANNSUedaBridge.SchwarzianNormalization

/-! # ANNS III.3.13. Changes of coordinate tangent to the identity. -/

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

/-- The tangent-to-identity change is defined by its second derivative. -/
def changeBy (b z : ℂ) : ℂ := z + b/2 * (z*z)

@[simp] theorem change_zero (b : ℂ) : changeBy b 0 = 0 := by simp [changeBy]

theorem change_analytic (b : ℂ) : AnalyticAt ℂ (changeBy b) x :=
  analyticAt_id.add (analyticAt_const.mul (analyticAt_id.mul analyticAt_id))

theorem change_first (b z : ℂ) : deriv (changeBy b) z = 1 + b*z := by
  have t := hasDerivAt_id' z
  refine (t.add ((t.mul t).const_mul (b/2))).deriv.trans ?_
  ring

@[simp] theorem change_tangent (b : ℂ) : deriv (changeBy b) 0 = 1 := by
  rw [change_first,mul_zero,add_zero]

@[simp] theorem change_second (b : ℂ) : deriv (deriv (changeBy b)) x = b := by
  rw [funext (change_first b)]
  exact (((hasDerivAt_id' x).const_mul b).const_add 1).deriv.trans (mul_one _)

theorem transport (p : AnalyticAt ℂ f 0) (p₀ : f 0 = 0) (b : ℂ) :
    ∃ g, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ changeBy b ∘ g =ᶠ[𝓝 0] f ∘ changeBy b := by
  obtain ⟨c,hc⟩ := Germ.represents (change_analytic b) (change_zero b)
    ((change_tangent b).trans_ne one_ne_zero)
  have t : AnalyticAt ℂ f (changeBy b 0) := by rwa [change_zero]
  have d := t.comp (change_analytic b)
  have e : (f ∘ changeBy b) 0 = 0 := by rw [comp_apply,change_zero,p₀]
  have a : AnalyticAt ℂ c.e.symm ((f ∘ changeBy b) 0) := by
    rw [e]
    exact c.inverse _ c.target
  refine ⟨_,a.comp d,(congrArg _ e).trans c.symm_zero,?_⟩
  have m : Tendsto (f ∘ changeBy b) (𝓝 0) (𝓝 0) := by simpa only [e] using d.continuousAt.tendsto
  filter_upwards [m (c.e.open_target.mem_nhds c.target)] with z hz
  exact (congrFun hc.symm _).trans (c.e.right_inv hz)

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
