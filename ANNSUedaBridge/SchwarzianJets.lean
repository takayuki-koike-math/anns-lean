module

public import ANNSUedaBridge.SchwarzianLinear

/-! # ANNS III.3.13. Uniqueness of a germ with prescribed Schwarzian and two-jet. -/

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

theorem equal_linear (hu : AnalyticAt ℂ f 0) (hv : AnalyticAt ℂ g 0)
    (ha : AnalyticAt ℂ u 0) (hz : f 0 = g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), deriv f z - deriv g z = u z * (f z-g z)) :
    f =ᶠ[𝓝 0] g := by
  have h : (fun z => f z-g z) =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) := by
    refine zero_of_linear (hu.sub hv) ha (sub_eq_zero.mpr hz) ?_
    filter_upwards [he,hu.eventually_analyticAt,hv.eventually_analyticAt] with z e a b
    exact (a.differentiableAt.hasDerivAt.sub b.differentiableAt.hasDerivAt).deriv.trans e
  exact h.mono fun _ e => sub_eq_zero.mp e

theorem pre_injective (p : Regular f 0) (q : Regular g 0) (hv : f 0 = g 0)
    (h₁ : deriv f 0 = deriv g 0) (he : A f =ᶠ[𝓝 0] A g) : f =ᶠ[𝓝 0] g := by
  have u : deriv f =ᶠ[𝓝 (0:ℂ)] deriv g := by
    refine equal_linear p.analytic.deriv q.analytic.deriv p.pre h₁ ?_
    filter_upwards [he,p.near,q.near] with z e a b
    rw [mul_sub,a.pre_mul,e,b.pre_mul]
  refine equal_linear p.analytic q.analytic (show AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) 0 from analyticAt_const) hv ?_
  filter_upwards [u] with z e
  rw [e,sub_self,zero_mul]

/-- Three jet conditions eliminate the Möbius ambiguity. -/
theorem injective (p : Regular f 0) (q : Regular g 0) (hv : f 0 = g 0)
    (h₁ : deriv f 0 = deriv g 0)
    (h₂ : deriv (deriv f) 0 = deriv (deriv g) 0) (he : S f =ᶠ[𝓝 0] S g) :
    f =ᶠ[𝓝 0] g := by
  apply pre_injective p q hv h₁
  have t : AnalyticAt ℂ (fun z => (A f z + A g z)/2) 0 :=
    (p.pre.add q.pre).div analyticAt_const (by norm_num)
  refine equal_linear p.pre q.pre t (by rw [A,A,h₁,h₂]) ?_
  filter_upwards [he,p.near,q.near] with z e a b
  rw [a.identity,b.identity,e]
  ring

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
