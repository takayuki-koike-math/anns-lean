module

public import ANNSUedaBridge.SchroederComparison
public import ANNSUedaBridge.DynamicsLeadingTerm
public import ANNSUeda.Suspension.InputJet

/-! # ANNS III.3.13. Schwarzian and pre-Schwarzian derivatives at regular points. -/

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

/-- The pre-Schwarzian derivative. -/
def A (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (deriv f) z / deriv f z

/-- The normalization on p. 567. No regularity is asserted at critical points. -/
def S (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv (deriv f)) z / deriv f z - (3/2 : ℂ) * (A f z)^2

structure Regular (f : ℂ → ℂ) (x : ℂ) : Prop where
  analytic : AnalyticAt ℂ f x
  nonzero : deriv f x ≠ 0

namespace Regular

theorem near (p : Regular f x) : ∀ᶠ z in 𝓝 x, Regular f z := by
  refine (p.analytic.eventually_analyticAt.and
    (p.analytic.deriv.continuousAt.eventually_ne p.nonzero)).mono ?_
  exact fun _ e => ⟨e.1,e.2⟩

theorem comp (p : Regular f (g x)) (q : Regular g x) : Regular (f ∘ g) x := by
  refine ⟨p.analytic.comp q.analytic,?_⟩
  rw [deriv_comp _ p.analytic.differentiableAt q.analytic.differentiableAt]
  exact mul_ne_zero p.nonzero q.nonzero

theorem pre (p : Regular f x) : AnalyticAt ℂ (A f) x :=
  p.analytic.deriv.deriv.div p.analytic.deriv p.nonzero

theorem schwarzian (p : Regular f x) : AnalyticAt ℂ (S f) x :=
  (p.analytic.deriv.deriv.deriv.div p.analytic.deriv p.nonzero).sub
    (analyticAt_const.mul (p.pre.pow 2))

theorem pre_mul (p : Regular f x) : A f x * deriv f x = deriv (deriv f) x :=
  div_mul_cancel₀ _ p.nonzero

theorem identity (p : Regular f x) :
    deriv (A f) x = S f x + (A f x)^2 / 2 := by
  unfold S A
  refine (deriv_div p.analytic.deriv.deriv.differentiableAt
    p.analytic.deriv.differentiableAt p.nonzero).trans ?_
  field_simp [p.nonzero]
  ring

end Regular
end Schwarzian
end
end ANNS.ChapterIII.Dynamics
