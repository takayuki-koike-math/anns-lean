module

public import ANNSUedaBridge.DynamicsLogSeries

/-! # ANNS III.3.8. From the additive equation to a local holomorphic coordinate -/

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


theorem Leading.analytic (h : Leading f d a) : AnalyticAt ℂ f 0 := by
  obtain ⟨b,hb,_,e⟩ := (leading_iff h.1).mp h
  exact ((analyticAt_id.pow d).mul hb).congr (EventuallyEq.symm (show f =ᶠ[𝓝 0] (fun z => z ^ d * b z) from e))

theorem Leading.zero (h : Leading f d a) (hd : 2 ≤ d) : f 0 = 0 := by
  obtain ⟨b,hb,_,e⟩ := (leading_iff h.1).mp h
  rw [e.self_of_nhds,zero_pow (show d ≠ 0 by omega),zero_mul]

theorem Leading.attracting (h : Leading f d a) (hd : 2 ≤ d) : Attracting f :=
  super_attracting (h.hasDeriv hd).deriv

structure Coordinate (f : ℂ → ℂ) (d : ℕ) (c : ℂ) (h : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ h 0
  zero : h 0 = 0
  first : deriv h 0 = c
  equation : ∀ᶠ z in 𝓝 (0:ℂ), h (f z) = h z ^ d

namespace Boettcher
variable {s t u : ℂ → ℂ}

def scale (c : ℂ) (s : ℂ → ℂ) (z : ℂ) := c * z * Complex.exp (s z)

theorem scale_analytic (hs : AnalyticAt ℂ s 0) (c : ℂ) : AnalyticAt ℂ (scale c s) 0 :=
  (analyticAt_const.mul analyticAt_id).mul hs.cexp

theorem scale_first (hs : AnalyticAt ℂ s 0) (hz : s 0 = 0) (c : ℂ) :
    deriv (scale c s) 0 = c := by
  have e := ((hasDerivAt_id' (0:ℂ)).const_mul c).mul hs.cexp.differentiableAt.hasDerivAt
  simpa only [comp_apply,hz,Complex.exp_zero,mul_one,mul_zero,zero_mul,add_zero] using! e.deriv

theorem scale_eq (hd : 2 ≤ d) (hc : c^(d-1) = a) (e : f z = a * z^d * Complex.exp (u z))
    (s : ℂ → ℂ) :
    scale c s (f z) = c^d * z^d * Complex.exp (u z + s (f z)) := by
  have h : c^d = c * a := by
    rw [← hc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
  unfold scale
  rw [Complex.exp_add,h]
  linear_combination c * Complex.exp (s (f z)) * e

theorem scale_pow (c z : ℂ) (s : ℂ → ℂ) (d : ℕ) :
    scale c s z ^ d = c^d * z^d * Complex.exp (d * s z) := by
  rw [scale,mul_pow,mul_pow,Complex.exp_natCast_mul]

theorem from_solution (hd : 2 ≤ d) (hc : c^(d-1) = a)
    (e : ∀ᶠ z in 𝓝 (0:ℂ), f z = a * z^d * Complex.exp (u z))
    (v : Solves f u s d) : Coordinate f d c (scale c s) := by
  refine ⟨scale_analytic v.1 _,by simp [scale],scale_first v.1 v.2.1 _,?_⟩
  filter_upwards [e,v.2.2] with z hz hv
  rw [scale_eq hd hc hz,scale_pow,hv]

end Boettcher

end
end ANNS.ChapterIII.Dynamics
