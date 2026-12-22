module

public import ANNSUedaBridge.WeldingRadial

/-! # ANNS III.3.11. Holomorphic extensions of positive circle maps preserve the outer side. -/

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

/-- The derivative sends the positive tangent ix to r i f(x) with r>0.
Written as a complex derivative along the circle so it agrees with any
holomorphic extension. -/
def Positive (f : ℂ → ℂ) : Prop :=
  ∀ x ∈ rim, ∃ (r : ℝ) (d : ℂ), 0 < r ∧ HasDerivWithinAt f d rim x ∧ x*d = (r:ℂ)*f x

theorem Positive.congr (p : Positive f) (e : EqOn f g rim) : Positive g := by
  intro x hx
  obtain ⟨r,d,w,t,u⟩ := p x hx
  exact ⟨r,d,w,t.congr (fun _ hy => (e hy).symm) (e hx).symm,by rwa [← e hx]⟩

theorem outward_near (hx : x ∈ rim) (hd : HasStrictDerivAt f d x) (hr : 0 < r)
    (e : x*d = (r:ℂ)*f x) (hf : MapsTo f rim rim) :
    ∀ᶠ y in 𝓝 x, y ∈ outside → f y ∈ outside := by
  have t := project_limit hx
  have h := (tendsto_id.prodMk_nhds t).eventually
    (hd.hasStrictFDerivAt.isLittleO.bound (half_pos hr))
  have m : Tendsto (fun z => z*d-(r:ℂ)*f z) (𝓝 x) (𝓝 0) := by
    have b : ContinuousAt (fun z => z*d-(r:ℂ)*f z) x :=
      (continuousAt_id.mul continuousAt_const).sub (continuousAt_const.mul hd.hasDerivAt.continuousAt)
    simpa only [e,sub_self] using b.tendsto
  have a := (m.comp t) (ball_mem_nhds (0:ℂ) (half_pos hr))
  filter_upwards [h,a,isOpen_ne.mem_nhds (unit_ne hx)] with z v w hz y
  have b := project_unit hz
  exact radial_estimate (sub_nonneg.mpr y) hr b (hf b) (split_radial hz)
    v (mem_ball_zero_iff.mp w).le

theorem Positive.outward (p : Positive f) (h : MapsTo f rim rim) (a : AnalyticOnNhd ℂ f rim) :
    Outward f := by
  intro x hx
  obtain ⟨r,d,v,t,u⟩ := p x hx
  have m := (a _ hx).hasStrictDerivAt
  have e := (rim_diff x hx).eq_deriv _ t m.hasDerivAt.hasDerivWithinAt
  exact outward_near hx m v (e ▸ u) h

end Welding
end
end ANNS.ChapterIII.Dynamics
