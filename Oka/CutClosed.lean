module

public import Oka.CutCodes

/-! Closedness of finite relations implies that the matching condition is closed, and that the section space receives a Fréchet quotient topology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U L V : Opens X} {I J : Type} [Fintype I] [Fintype J]
namespace Charts
variable [Context A]



/-- Local analytic issue. The coefficients carry their chosen Fréchet
topology, and no topology on the module of sections is assumed. -/
def ClosedRows (M : SheafOfModules.{0} A.R) : Prop :=
  ∀ {U : Opens X} {I : Type} [Fintype I] (s : I → Sec M U),
    IsClosed {x : Row A.R I U | lin s le_rfl x = 0}

omit [Context A] in
theorem lin_diff (g : I → Sec M U) (s : J → Sec M V) (i : L ≤ U) (j : L ≤ V)
    (a : Row A.R I U) (b : Row A.R J V) :
    lin (Sum.elim (fun u => rst M i (g u)) (fun v => rst M j (s v))) le_rfl
      (Sum.elim (cut i a) (-cut j b)) = lin g i (cut i a) - lin s j (cut j b) := by
  simp only [lin,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,rst_id,Pi.neg_apply,
    neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

omit [Fintype I] in
theorem continuous_cut (i : L ≤ U) : Continuous (cut (R := A.R) (I := I) i) := by
  have h : Continuous (ρ A.R i) := cont_res i
  exact continuous_pi fun j => h.comp (continuous_apply j)

variable (C : Charts A M)

theorem closed_code (h : ClosedRows M) (U : Opens X) :
    IsClosed (C.code U : Set (C.Rows U)) := by
  apply isClosed_of_closure_subset
  intro x hx i j P a b
  let g : C.J i.val ⊕ C.J j.val → Sec M P :=
    Sum.elim (fun u => rst M a (C.gen i u)) (fun v => rst M b (C.gen j v))
  let f (y : C.Rows U) : Row A.R (C.J i.val ⊕ C.J j.val) P :=
    Sum.elim (cut a (y i)) (-cut b (y j))
  have hf : Continuous f := by
    apply continuous_pi
    rintro (u|v)
    · exact (continuous_apply u).comp ((continuous_cut a).comp (continuous_apply i))
    · exact ((continuous_apply v).comp ((continuous_cut b).comp (continuous_apply j))).neg
  have eq (y : C.Rows U) : lin g le_rfl (f y) = 0 ↔
      lin (C.gen i) a (cut a (y i)) = lin (C.gen j) b (cut b (y j)) := by
    unfold g f
    rw [lin_diff,sub_eq_zero]
  exact (eq x).mp (closure_minimal (s := (C.code U : Set (C.Rows U)))
    (fun y hy => (eq y).mpr (hy i j P a b)) ((h g).preimage hf) hx)

theorem closed_kernel (h : ClosedRows M) (U : Opens X) :
    IsClosed ((C.project U).ker : Set (C.code U)) := by
  apply isClosed_of_closure_subset
  intro x hx
  change C.project U x = 0
  apply C.unique (C.unpack_eq x)
  intro i
  rw [rst_zero]
  have e : Continuous (fun y : C.code U => y.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  apply closure_minimal _ ((h (C.gen i)).preimage e) hx
  intro y hy
  change C.project U y = 0 at hy
  exact (C.unpack_eq y i).trans ((congrArg (rst M i.property) hy).trans (rst_zero _ _))

theorem frechet (h : ClosedRows M) (U : Opens X) :
    ∃ H : Frechet (Sec M U),
      let _ := H.t
      Continuous (C.project U) ∧ IsOpenMap (C.project U) := by
  let _ : CompleteSpace (C.code U) := (C.closed_code h U).isComplete.completeSpace_coe
  let _ : IsUniformAddGroup (C.code U) := by
    constructor
    exact ((uniformContinuous_subtypeVal.comp uniformContinuous_fst).sub
      (uniformContinuous_subtypeVal.comp uniformContinuous_snd)).subtype_mk _
  let _ : Countable (C.ix U) := inferInstance
  let _ : ∀ i : C.ix U, SecondCountableTopology (Row A.R (C.J i.val) (C.D i.val)) := fun i => by
    let _ : Countable (C.J i.val) := inferInstance
    infer_instance
  let _ : SecondCountableTopology (C.Rows U) := inferInstance
  let _ : SecondCountableTopology (C.code U) :=
    inferInstanceAs (SecondCountableTopology ↥(C.code U : Set (C.Rows U)))
  exact Frechet.quotient (C.project U) (C.onto_project U) (C.closed_kernel h U)

end Charts

end Oka.Grauert.Cut
