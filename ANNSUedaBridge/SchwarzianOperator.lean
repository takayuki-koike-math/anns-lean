module

public import ANNSUedaBridge.SchwarzianRotation

/-! # ANNS III.3.13. The differential-invariant equation. -/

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

def D (μ : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ := μ^2 * u (μ*z) - u z

def pull (f h : ℂ → ℂ) (z : ℂ) : ℂ := S f (h z) * (deriv h z)^2

theorem D_analytic (μ : ℂ) (u₀ : AnalyticAt ℂ u 0) : AnalyticAt ℂ (D μ u) 0 := by
  have e : AnalyticAt ℂ u (μ * 0) := by rwa [mul_zero]
  exact (analyticAt_const.mul (e.comp (analyticAt_const.mul analyticAt_id))).sub u₀

theorem pull_analytic (p : Regular f 0) (hh : AnalyticAt ℂ h 0) (h₀ : h 0 = 0) :
    AnalyticAt ℂ (pull f h) 0 := by
  have t := p.schwarzian
  exact ((show AnalyticAt ℂ (S f) (h 0) by rwa [h₀]).comp hh).mul (hh.deriv.pow 2)

theorem equation_iff (p : Regular f 0) (q : Regular h 0) (h₀ : h 0 = 0) (u : μ ≠ 0) :
    S (f ∘ h) =ᶠ[𝓝 0] S (h ∘ R μ) ↔ D μ (S h) =ᶠ[𝓝 0] pull f h := by
  have a : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [h₀] using q.analytic.continuousAt.tendsto
  have b : Tendsto (R μ) (𝓝 0) (𝓝 0) := by
    simpa only [rot_zero] using (rot_regular (x:=0) u).analytic.continuousAt.tendsto
  have e : ∀ᶠ z in 𝓝 (0:ℂ), S (f ∘ h) z = S (h ∘ R μ) z ↔
      D μ (S h) z = pull f h z := by
    filter_upwards [a.eventually p.near,q.near,b.eventually q.near] with z h₁ h₂ h₃
    rw [chain h₁ h₂,chain h₃ (rot_regular u),rot_first,rot_schwarzian,add_zero,
      D,pull,R,sub_eq_iff_eq_add,mul_comm (μ^2),eq_comm]
  exact ⟨fun t => (e.and t).mono fun _ v => v.1.mp v.2,
    fun t => (e.and t).mono fun _ v => v.1.mpr v.2⟩

theorem equation (p : Regular f 0) (u : μ ≠ 0) (l : Linearizing f μ h) :
    D μ (S h) =ᶠ[𝓝 0] pull f h :=
  (equation_iff p ⟨l.analytic,l.first.trans_ne one_ne_zero⟩ l.zero u).mp (congr l.equation)

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
