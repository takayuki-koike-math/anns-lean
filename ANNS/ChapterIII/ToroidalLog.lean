module

public import ANNS.ChapterIII.ToroidalGroup
public import Mathlib.Analysis.Complex.BranchLogRoot

/-! # ANNS III.2.202. Entire logarithms and uniqueness up to an additive constant -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

def Holomorphic (f : E → ℂ) := ∀ x,AnalyticAt ℂ f x

def HolUnit (f : E → ℂ) := Holomorphic f ∧ ∀ x,f x ≠ 0

theorem Holomorphic.cont (h : Holomorphic f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

theorem Holomorphic.translated (h : Holomorphic f) (v : E) :
    Holomorphic (fun x => f (x+v)) :=
  fun _ => (h _).comp (analyticAt_id.add analyticAt_const)

theorem Holomorphic.sub (hf : Holomorphic f) (hg : Holomorphic g) :
    Holomorphic (fun x => f x - g x) := fun x => (hf x).sub (hg x)

theorem Holomorphic.add (hf : Holomorphic f) (hg : Holomorphic g) :
    Holomorphic (fun x => f x + g x) := fun x => (hf x).add (hg x)

theorem Holomorphic.exp (hf : Holomorphic f) : HolUnit (Complex.exp ∘ f) :=
  ⟨fun x => (hf x).cexp,fun _ => Complex.exp_ne_zero _⟩

theorem constant_log (hf : Continuous f) (he : ∀ x, Complex.exp (f x) = Complex.exp (f 0)) :
    ∀ x,f x = f 0 := by
  have h : f = fun _ => f 0 :=
    Complex.isCoveringMap_exp.eq_of_comp_eq hf continuous_const
      (funext fun x => Subtype.ext (he x)) 0 rfl
  exact congrFun h

theorem log_diff (hf : Holomorphic f) (hg : Holomorphic g)
    (h : ∀ x, Complex.exp (f x) = Complex.exp (g x)) :
    ∀ x,f x - g x = f 0 - g 0 := by
  apply constant_log (hf.sub hg).cont
  intro x
  simp only [Complex.exp_sub,h,div_self (Complex.exp_ne_zero _)]

theorem HolUnit.logarithm (hf : HolUnit f) :
    ∃ g : E → ℂ, Holomorphic g ∧ ∀ z, Complex.exp (g z) = f z := by
  obtain ⟨g,⟨_,he⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f,hf.1.cont⟩ : C(E,ℂ)) (Complex.exp_log (hf.2 0)) hf.2
  have e (z : E) : Complex.exp (g z) = f z := congrFun he z
  refine ⟨g,fun x => ?_,e⟩
  let b (z : E) := branch (f x) (f z)
  let d (z : E) := b z + (g x - b x)
  have a : AnalyticAt ℂ d x :=
    ((branch_analytic (hf.2 x)).comp (hf.1 x)).add analyticAt_const
  obtain ⟨U,hU,hx,hi⟩ := Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (g x)
  have hd : d x = g x := add_sub_cancel _ _
  apply a.congr
  filter_upwards [a.continuousAt.eventually (hU.eventually_mem (hd.symm ▸ hx : d x ∈ U)),
    g.continuous.continuousAt.eventually (hU.eventually_mem hx)] with z hz ht
  apply hi hz ht
  apply Subtype.ext
  change Complex.exp (b z + (g x - b x)) = Complex.exp (g z)
  rw [Complex.exp_add,Complex.exp_sub,e,e,show Complex.exp (b x) = _ from branch_exp (hf.2 x) (hf.2 x),
    div_self (hf.2 x),mul_one]
  exact branch_exp (hf.2 x) (hf.2 z)

end ANNS.ChapterIII.Kazama.Toroidal
