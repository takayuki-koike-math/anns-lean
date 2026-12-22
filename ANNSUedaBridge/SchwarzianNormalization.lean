module

public import ANNSUedaBridge.SchwarzianOperator

/-! # ANNS III.3.13. Equivalence after killing the quadratic term. -/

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

/-- Normalized germs with vanishing quadratic coefficient. -/
structure Jet (f : ℂ → ℂ) (μ : ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  zero : f 0 = 0
  first : deriv f 0 = μ
  second : deriv (deriv f) 0 = 0

theorem Jet.regular (p : Jet f μ) (u : μ ≠ 0) : Regular f 0 :=
  ⟨p.analytic,p.first.trans_ne u⟩

theorem rot_jet (μ : ℂ) : Jet (R μ) μ :=
  ⟨analyticAt_const.mul analyticAt_id,rot_zero,rot_first,rot_second⟩

theorem Jet.comp {ν : ℂ} (p : Jet f μ) (q : Jet g ν) : Jet (f ∘ g) (μ*ν) := by
  have a : AnalyticAt ℂ f (g 0) := by rw [q.zero]; exact p.analytic
  refine ⟨a.comp q.analytic,by rw [comp_apply,q.zero,p.zero],?_,?_⟩
  · rw [deriv_comp _ a.differentiableAt q.analytic.differentiableAt,q.zero,p.first,q.first]
  rw [second_comp a q.analytic,q.zero,p.second,q.second,zero_mul,mul_zero,add_zero]

theorem Jet.ext (p : Jet f μ) (q : Jet g μ) (u : μ ≠ 0) (e : S f =ᶠ[𝓝 0] S g) :
    f =ᶠ[𝓝 0] g :=
  injective (p.regular u) (q.regular u) (p.zero.trans q.zero.symm)
    (p.first.trans q.first.symm) (p.second.trans q.second.symm) e

theorem fixed_iff (p : Jet f μ) (q : Jet h 1) (u : μ ≠ 0) :
    Linearizing f μ h ↔ D μ (S h) =ᶠ[𝓝 0] pull f h := by
  refine ⟨equation (p.regular u) u,fun e => ⟨q.analytic,q.zero,q.first,?_⟩⟩
  have a : Jet (f ∘ h) μ := by simpa only [mul_one] using p.comp q
  have b : Jet (h ∘ R μ) μ := by simpa only [one_mul] using q.comp (rot_jet μ)
  exact a.ext b u ((equation_iff (p.regular u) (q.regular one_ne_zero) q.zero u).mpr e)

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
