module

public import ANNSUedaBridge.GermPeriod

/-! # ANNS IV.6.10. Injectivity of exp on germs vanishing at a point. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
namespace AnalyticGerm
variable {x : X} {D : Set X} {f : X → ℂ} {z : ℂ} {U : Opens C}

open Line.InfinitesimalLayer
variable {a : ∀ p : U, Stalk p.val.val}

theorem exp_local {a : Stalk x} (ha : eval x a = 0) (h : exp a = 1) : a = 0 := by
  obtain ⟨D,ho,hx,f,hf,rfl⟩ := representative a
  have he : ∀ᶠ y in 𝓝ˢ ({x} : Set X), Complex.exp (f y) = 1 :=
    Filter.Germ.coe_eq.mp (congrArg Subtype.val h)
  rw [nhdsSet_singleton] at he
  have hi : Tendsto (fun y => (f y).im) (𝓝 x) (𝓝 0) := by
    have hc := Complex.continuous_im.continuousAt.comp
      (hf.continuousOn.continuousAt (ho.mem_nhds hx))
    change f x = 0 at ha
    simpa only [ContinuousAt,Function.comp_def,ha,Complex.zero_im] using hc
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set X), f y = 0
  rw [nhdsSet_singleton]
  filter_upwards [he,hi.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with y hy hy'
  exact (Complex.log_exp hy'.1 hy'.2.le).symm.trans ((congrArg Complex.log hy).trans Complex.log_one)

theorem exponential_local {a : Stalk x} (ha : eval x a = 0) (h : exponential x a = 0) : a = 0 := by
  have e := congrArg (fun t : Star x => t.toMul.val) h
  have he : constant x period * a = 0 := exp_local (by rw [map_mul,ha,mul_zero]) e
  exact (cancel_left a).symm.trans (by rw [he,mul_zero])

theorem injective_zero {a b : Stalk x} (ha : eval x a = 0) (hb : eval x b = 0)
    (h : exponential x a = exponential x b) : a = b := by
  apply sub_eq_zero.mp
  exact exponential_local (by rw [map_sub,ha,hb,sub_zero]) (by rw [map_sub,h,sub_self])

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
