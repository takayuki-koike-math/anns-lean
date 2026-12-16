module

public import Oka.CutAmbientCode

/-! Closed conditions on values and quotient topology for the functions on a possibly singular reduced space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
open scoped Entire Charts
namespace Ambient
variable (C : Ambient A U)



theorem continuous_value (r : C.B) (x : C.W r) :
    Continuous (fun z : C.E => C.atPoint r x (z r)) :=
  (show Continuous (C.atPoint r x) from hol_cont_ev (Poly.smooth _) _).comp (continuous_apply r)

theorem closed : IsClosed (C.code : Set C.E) := by
  apply isClosed_of_closure_subset
  intro z hz
  apply C.glue
  intro r t x hr ht
  apply closure_minimal _
    (isClosed_eq (C.continuous_value r ⟨x,hr⟩) (C.continuous_value t ⟨x,ht⟩)) hz
  rintro _ ⟨a,ha⟩
  exact (ha r _).trans (ha t ⟨x,ht⟩).symm

theorem closed_ker : let _ := C.real; IsClosed (C.project.ker : Set C.code) := by
  let _ := C.real
  apply isClosed_of_closure_subset
  intro z hz
  change C.project z = 0
  apply C.unique (C.project_eq _)
  intro r x
  apply closure_minimal _ (isClosed_eq ((C.continuous_value r x).comp continuous_subtypeVal)
    continuous_const) hz
  intro t ht
  change C.project t = 0 at ht
  exact (C.project_eq t r x).trans (congrArg (A.ev _) ht)

theorem frechet :
    let _ := C.real
    ∃ H : Frechet (Coeff A.R U), let _ := H.t
    Continuous (C.project) ∧ IsOpenMap C.project := by
  let _ := C.real
  let _ : CompleteSpace C.code := C.closed.isComplete.completeSpace_coe
  let _ : IsUniformAddGroup C.code := by
    constructor
    exact ((uniformContinuous_subtypeVal.comp uniformContinuous_fst).sub
      (uniformContinuous_subtypeVal.comp uniformContinuous_snd)).subtype_mk _
  let _ : SecondCountableTopology C.E := inferInstance
  let _ : SecondCountableTopology C.code :=
    inferInstanceAs (SecondCountableTopology ↥(C.code : Set C.E))
  exact Frechet.quotient C.project C.onto C.closed_ker

variable [TopologicalSpace (Coeff A.R U)]
theorem eval_cont (hc : Continuous C.project) (ho : IsOpenMap C.project) (p : U) :
    Continuous (A.ev p) := by
  apply (ho.isQuotientMap hc C.onto).continuous_iff.mpr
  obtain ⟨r,hr⟩ := C.cover p p.property
  have eq : A.ev p ∘ C.project = (fun z : C.code => C.atPoint r ⟨p,hr⟩ (z.val r)) :=
    funext fun z => (C.project_eq z r ⟨p,hr⟩).symm
  rw [eq]
  exact (C.continuous_value _ _).comp continuous_subtypeVal

theorem mult_cont (hc : Continuous C.project) (ho : IsOpenMap C.project) :
    ContinuousMul (Coeff A.R U) := by
  have h : Continuous (fun p : C.code × C.code => C.prod p.1 p.2) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro r
    exact ((continuous_apply r).comp (continuous_subtypeVal.comp continuous_fst)).mul
      ((continuous_apply r).comp (continuous_subtypeVal.comp continuous_snd))
  constructor
  apply ((ho.prodMap ho).isQuotientMap (hc.prodMap hc) (C.onto.prodMap C.onto)).continuous_iff.mpr
  have e := hc.comp h
  simp only [Function.comp_def,C.prod_eq] at e
  exact e

end Ambient

end Oka.Grauert.Cut
