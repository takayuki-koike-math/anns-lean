module

public import ANNSUedaBridge.WeldingTube

/-! # ANNS III.3.11. Holomorphic inverse of an analytic trace. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

theorem analytic_inv (t : AnalyticAt ℂ f x) (p : deriv f x ≠ 0)
    (h : InjOn f V) (m : V ∈ 𝓝 x) :
    AnalyticAt ℂ (invFunOn f V) (f x) := by
  let q := t.hasStrictDerivAt.localInverse f _ _ p
  have a : AnalyticAt ℂ q (f x) := t.analyticAt_localInverse p
  have b : q (f x) = x := (t.hasStrictDerivAt.eventually_left_inverse p).self_of_nhds
  have c : Tendsto q (𝓝 (f x)) (𝓝 x) := by
    simpa only [b] using a.continuousAt.tendsto
  apply a.congr
  filter_upwards [t.hasStrictDerivAt.eventually_right_inverse p,c m] with y r w
  have l : invFunOn f V (f (q y)) = q y := h.leftInvOn_invFunOn w
  rw [show f (q y) = y from r] at l
  exact l.symm

theorem Positive.deriv_ne (p : Positive k) (m : MapsTo k rim rim)
    (t : AnalyticAt ℂ k x) (hx : x ∈ rim) : deriv k x ≠ 0 := by
  obtain ⟨r,d,w,u,c⟩ := p x hx
  rw [(rim_diff x hx).eq_deriv _ t.hasStrictDerivAt.hasDerivAt.hasDerivWithinAt u]
  intro h
  rw [h,mul_zero] at c
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr w.ne') (unit_ne (m hx))) c.symm

theorem Diffeo.analytic_inv (d : Diffeo k l) (t : TraceAnalytic k) :
    TraceAnalytic l := by
  obtain ⟨F,a,e⟩ := t
  have b : MapsTo F rim rim := fun z hz => by rw [e hz];exact d.maps hz
  have c : ∀ x ∈ rim, deriv F x ≠ 0 := fun x hx =>
    (d.pos.congr e.symm).deriv_ne b (a x hx) hx
  have h : InjOn F rim := fun _ hu _ hv r =>
    d.left.injOn hu hv ((e hu).symm.trans (r.trans (e hv)))
  obtain ⟨V,w,r,s⟩ := tube a c h
  have m (x) (hx : x ∈ rim) : F (l x) = x := (e (d.back hx)).trans (d.right hx)
  refine ⟨invFunOn F V,fun x hx => ?_,fun x hx => ?_⟩
  · exact m x hx ▸ (Welding.analytic_inv (a _ (d.back hx)) (c _ (d.back hx))
      s (w.mem_nhds (r (d.back hx))))
  have v := s.leftInvOn_invFunOn (r (d.back hx))
  rwa [m x hx] at v

end Welding
end
end ANNS.ChapterIII.Dynamics
