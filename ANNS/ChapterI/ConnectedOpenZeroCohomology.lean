module

public import ANNS.ChapterI.PoincareStarDomain

/-! # I.8.45: zeroth de Rham cohomology is the coefficient space

Evaluation at any point of a nonempty connected open set is a complex-linear
equivalence from the actual kernel of d on zero-forms to the coefficient
space. Its inverse is the constant zero-form. In particular, for scalar
complex coefficients this is the asserted H^0 = C.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace ContinuousAlternatingMap
open scoped ContDiff Topology

namespace ANNS.OpenEuclideanForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  (U : Opens E)

local instance : AddCommGroup (ZeroCohomology (F := F) U) := (d (F := F) (p := 0) U).ker.addCommGroup
local instance : Module ℂ (ZeroCohomology (F := F) U) := (d (F := F) (p := 0) U).ker.module

def constantForm (c : F) : Space (F := F) U 0 :=
  pack U (fun _ ↦ constOfIsEmpty ℝ E (Fin 0) c) contDiffOn_const

theorem d_constantForm (c : F) : d U (constantForm U c)=0 := by
  apply ext_of_eqOn U
  intro x hx
  rw [d_apply_mem U _ hx]
  change extDeriv (pack U (fun _ ↦ constOfIsEmpty ℝ E (Fin 0) c) contDiffOn_const : E → _) x=0
  rw [(pack_eventuallyEq U _ contDiffOn_const hx).extDeriv_eq]
  simp only [extDeriv,fderiv_const_apply]
  exact (alternatizeUncurryFinCLM ℝ E F).map_zero

def constantClass (c : F) : ZeroCohomology (F := F) U := ⟨constantForm U c,d_constantForm U c⟩

def zeroEquiv (hc : IsPreconnected (U : Set E)) (a : E) (ha : a ∈ U) :
    ZeroCohomology (F := F) U ≃ₗ[ℂ] F where
  toFun η := η.val a (fun i : Fin 0 ↦ i.elim0)
  invFun := constantClass U
  left_inv η := by
    apply Subtype.ext
    apply ext_of_eqOn U
    intro x hx
    change constantForm U (η.val a (fun i : Fin 0 ↦ i.elim0)) x=η.val x
    have he := FormHomotopy.closed_zero_form_constant U.isOpen hc (smooth U η.val)
      (closed_on U η.property) hx ha
    rw [constantForm,pack_apply_mem U _ _ hx,he]
    apply ContinuousAlternatingMap.ext
    intro v
    change η.val a (fun i : Fin 0 ↦ i.elim0)=η.val a v
    congr 1
    exact Subsingleton.elim _ _
  right_inv c := by
    change constantForm U c a (fun i : Fin 0 ↦ i.elim0)=c
    rw [constantForm,pack_apply_mem U _ _ ha]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zeroEquiv_apply (hc : IsPreconnected (U : Set E)) (a : E) (ha : a ∈ U)
    (η : ZeroCohomology (F := F) U) :
    zeroEquiv U hc a ha η=η.val a (fun i : Fin 0 ↦ i.elim0) := rfl

def starZeroEquiv (hs : StarConvex ℝ 0 (U : Set E)) (h0 : (0 : E) ∈ U) :
    ZeroCohomology (F := F) U ≃ₗ[ℂ] F :=
  zeroEquiv U (hs.isPathConnected h0).isConnected.isPreconnected 0 h0

end ANNS.OpenEuclideanForms
