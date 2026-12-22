module

public import ANNSUedaBridge.GermLocalExp

/-! # ANNS IV.6.10. The unique normalized logarithm at a based unit. -/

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

def Based (u : Star x) := eval x u.toMul.val = 1

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem Based.analytic {u : Star x} (hu : Based u) :
    AnalyticAt ℂ Complex.log (eval x u.toMul.val) := by
  unfold Based at hu
  rw [hu]
  exact analyticAt_clog Complex.one_mem_slitPlane

/-- Branch divided by 2πi and taking 1 to zero. -/
def logarithm (u : Star x) (hu : Based u) : Stalk x :=
  constant x normalization * post u.toMul.val Complex.log hu.analytic

theorem logarithm_eval (u : Star x) (hu : Based u) : eval x (logarithm u hu) = 0 := by
  unfold Based at hu
  rw [logarithm,map_mul,post_eval,hu,Complex.log_one,mul_zero]

theorem exp_post_log (a : Stalk x) (h : eval x a ≠ 0)
    (hg : AnalyticAt ℂ Complex.log (eval x a)) : exp (post a Complex.log hg) = a := by
  obtain ⟨D,ho,hx,f,hf,rfl⟩ := representative a
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set X), Complex.exp (Complex.log (f y)) = f y
  rw [nhdsSet_singleton]
  change f x ≠ 0 at h
  filter_upwards [(hf.continuousOn.continuousAt (ho.mem_nhds hx)).eventually_ne h] with y hy
  exact Complex.exp_log hy

theorem exponential_logarithm (u : Star x) (hu : Based u) :
    exponential x (logarithm u hu) = u := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [exp_val,logarithm,cancel_right]
  exact exp_post_log _ (eval_ne x u) _

theorem regular_logarithm {b : ∀ p : U,Star p.val.val} (h : (along C).pred b)
    (hb : ∀ p : U, Based (b p)) :
    (convergent C).pred (U := U) (fun p : U => logarithm (b p) (hb p)) := by
  have ha : Regular (Subtype.val : C → X) (U := U) (fun p => (b p).toMul.val) := h
  exact Regular.mul (regular_const normalization)
    (ha.postcomp Complex.log (fun p : U => (hb p).analytic))

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
