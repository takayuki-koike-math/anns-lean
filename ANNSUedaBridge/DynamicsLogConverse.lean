module

public import ANNSUedaBridge.DynamicsLogUnique

/-! # ANNS III.3.8. Deriving the additive equation from any coordinate -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


namespace Boettcher
variable {s t u : ℂ → ℂ} {b : ℂ} {r : ℝ}

theorem via_solution (hd : 2 ≤ d) (hc : c^(d-1) = a) (hn : c ≠ 0)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0)
    (e : ∀ᶠ z in 𝓝 (0:ℂ), f z = a * z^d * Complex.exp (u z))
    (v : Coordinate f d c h) :
    ∃ s, Solves f u s d ∧ h =ᶠ[𝓝 0] scale c s := by
  obtain ⟨s,hs,hz,he⟩ := first_log v.analytic v.zero v.first hn
  refine ⟨s,⟨hs,hz,?_⟩,he⟩
  have q : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using hf.continuousAt.tendsto
  have j := log_exp_near (f:=fun z => (d:ℂ) * s z) (analyticAt_const.mul hs) (by simp [hz])
  have k := log_exp_near (f:=fun z => u z + s (f z))
    (hu.add ((show AnalyticAt ℂ s (f 0) from h0.symm ▸ hs).comp hf))
    (by simp [hu0,h0,hz])
  filter_upwards [j,k,v.equation,e,he,q.eventually he] with z hj hk hv h1 h2 h3
  by_cases hjz : z = 0
  · simp [hjz,h0,hu0,hz]
  have h4 : scale c s (f z) = scale c s z ^ d := h3.symm.trans (hv.trans (congrArg (· ^ d) h2))
  rw [scale_eq hd hc h1,scale_pow] at h4
  have w := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hn) (pow_ne_zero d hjz)) h4
  exact hj.symm.trans ((congrArg Complex.log w.symm).trans hk)

end Boettcher

end
end ANNS.ChapterIII.Dynamics
