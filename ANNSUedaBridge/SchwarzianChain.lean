module

public import ANNSUedaBridge.SchwarzianDerivative

/-! # ANNS III.3.13. The Schwarzian chain rule for locally biholomorphic maps. -/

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

theorem second_comp (p : AnalyticAt ℂ f (g x)) (q : AnalyticAt ℂ g x) :
    deriv (deriv (f ∘ g)) x = deriv (deriv f) (g x) * (deriv g x)^2 +
      deriv f (g x) * deriv (deriv g) x := by
  have t : deriv (f ∘ g) =ᶠ[𝓝 x] (fun z => deriv f (g z) * deriv g z) := by
    filter_upwards [q.continuousAt.eventually p.eventually_analyticAt,
      q.eventually_analyticAt] with z a b
    exact deriv_comp _ a.differentiableAt b.differentiableAt
  have u := p.deriv.differentiableAt.hasDerivAt.comp x q.differentiableAt.hasDerivAt
  refine (t.deriv_eq.trans (u.mul q.deriv.differentiableAt.hasDerivAt).deriv).trans ?_
  simp only [comp_apply]
  ring

theorem pre_chain (p : Regular f (g x)) (q : Regular g x) :
    A (f ∘ g) x = A f (g x) * deriv g x + A g x := by
  unfold A
  rw [second_comp p.analytic q.analytic,
    deriv_comp _ p.analytic.differentiableAt q.analytic.differentiableAt]
  field_simp [p.nonzero,q.nonzero]

theorem chain (p : Regular f (g x)) (q : Regular g x) :
    S (f ∘ g) x = S f (g x) * deriv g x ^ 2 + S g x := by
  have h : A (f ∘ g) =ᶠ[𝓝 x] (fun y => A f (g y) * deriv g y + A g y) := by
    filter_upwards [q.analytic.continuousAt.eventually p.near,q.near] with z a b
    exact pre_chain a b
  have t := p.pre.differentiableAt.hasDerivAt.comp x q.analytic.differentiableAt.hasDerivAt
  have w := h.deriv_eq.trans
    ((t.mul q.analytic.deriv.differentiableAt.hasDerivAt).add q.pre.differentiableAt.hasDerivAt).deriv
  rw [(p.comp q).identity,p.identity,q.identity,pre_chain p q,comp_apply,← q.pre_mul] at w
  linear_combination w

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
