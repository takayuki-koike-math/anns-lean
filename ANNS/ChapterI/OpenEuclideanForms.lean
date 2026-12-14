module

public import ANNS.ChapterI.ExteriorTestDerivative
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Smooth forms and the actual de Rham complex of an open Euclidean set

A form is represented by its coefficients on the open set, extended by zero
outside. Smoothness is required only on the open set. This normalization
removes any dependence on an arbitrary extension across the boundary.
The differential is mathlib's exterior derivative, normalized in the same
way; its complex linearity and square-zero identity are proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology

namespace ANNS.OpenEuclideanForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  (U : Opens E) (p : ℕ)

def space : Submodule ℂ (E → E [⋀^Fin p]→L[ℝ] F) where
  carrier := {η | ContDiffOn ℝ ∞ η U ∧ ∀ x,x ∉ U → η x=0}
  zero_mem' := ⟨contDiffOn_const,fun _ _ ↦ rfl⟩
  add_mem' hη hθ := ⟨hη.1.add hθ.1,fun x hx ↦ by simp [hη.2 x hx,hθ.2 x hx]⟩
  smul_mem' c η hη := ⟨hη.1.const_smul c,fun x hx ↦ by simp [hη.2 x hx]⟩

abbrev Space := space (F := F) U p

instance : CoeFun (Space (F := F) U p) (fun _ ↦ E → E [⋀^Fin p]→L[ℝ] F) :=
  ⟨fun η ↦ η.val⟩

variable {p}

theorem add_apply (η θ : Space (F := F) U p) (x : E) : (η+θ) x=η x+θ x := rfl

theorem smul_apply (c : ℂ) (η : Space (F := F) U p) (x : E) : (c • η) x=c • η x := rfl

theorem sub_apply (η θ : Space (F := F) U p) (x : E) : (η-θ) x=η x-θ x := rfl

theorem zero_apply (x : E) : (0 : Space (F := F) U p) x=0 := rfl

def pack (η : E → E [⋀^Fin p]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U) : Space (F := F) U p :=
  ⟨(U : Set E).indicator η,⟨hη.congr (fun _ hx ↦ indicator_of_mem hx η),
    fun _ hx ↦ indicator_of_notMem hx η⟩⟩

theorem pack_apply_mem (η : E → E [⋀^Fin p]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U)
    {x : E} (hx : x ∈ U) : pack U η hη x=η x := indicator_of_mem hx η

theorem pack_apply_notMem (η : E → E [⋀^Fin p]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U)
    {x : E} (hx : x ∉ U) : pack U η hη x=0 := indicator_of_notMem hx η

theorem smooth (η : Space (F := F) U p) : ContDiffOn ℝ ∞ (η : E → _) U := η.property.1

theorem apply_notMem (η : Space (F := F) U p) {x : E} (hx : x ∉ U) : η x=0 :=
  η.property.2 x hx

theorem differentiableAt (η : Space (F := F) U p) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (η : E → _) x :=
  ((smooth U η).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem pack_eventuallyEq (η : E → E [⋀^Fin p]→L[ℝ] F) (hη : ContDiffOn ℝ ∞ η U)
    {x : E} (hx : x ∈ U) : (pack U η hη : E → _)=ᶠ[𝓝 x] η :=
  Filter.mem_of_superset (U.isOpen.mem_nhds hx) (fun _ hy ↦ pack_apply_mem U η hη hy)

theorem ext_of_eqOn {η θ : Space (F := F) U p} (h : EqOn (η : E → _) θ U) : η=θ := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · exact h hx
  · rw [apply_notMem U η hx,apply_notMem U θ hx]

def d : Space (F := F) U p →ₗ[ℂ] Space (F := F) U (p+1) where
  toFun η := pack U (extDeriv (η : E → _))
    (ExteriorDerivative.contDiffOn_extDeriv E F p U.isOpen (smooth U η))
  map_add' η θ := by
    apply ext_of_eqOn U
    intro x hx
    simp only [pack_apply_mem U _ _ hx,Submodule.coe_add,Pi.add_apply]
    exact extDeriv_add (differentiableAt U η hx) (differentiableAt U θ hx)
  map_smul' c η := by
    apply ext_of_eqOn U
    intro x hx
    simp only [pack_apply_mem U _ _ hx,Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply]
    change ExteriorDerivative.alternation E F p (fderiv ℝ (c • (η : E → _)) x)=
      c • ExteriorDerivative.alternation E F p (fderiv ℝ (η : E → _) x)
    rw [fderiv_const_smul (differentiableAt U η hx),map_smul]

theorem d_apply_mem (η : Space (F := F) U p) {x : E} (hx : x ∈ U) :
    d U η x=extDeriv (η : E → _) x :=
  pack_apply_mem U _ (ExteriorDerivative.contDiffOn_extDeriv E F p U.isOpen (smooth U η)) hx

theorem d_eventuallyEq (η : Space (F := F) U p) {x : E} (hx : x ∈ U) :
    (d U η : E → _)=ᶠ[𝓝 x] extDeriv (η : E → _) :=
  pack_eventuallyEq U _ (ExteriorDerivative.contDiffOn_extDeriv E F p U.isOpen (smooth U η)) hx

theorem d_square (η : Space (F := F) U p) : d U (d U η)=0 := by
  apply ext_of_eqOn U
  intro x hx
  rw [d_apply_mem U _ hx,(d_eventuallyEq U η hx).extDeriv_eq]
  exact extDeriv_extDeriv_apply ((smooth U η).contDiffAt (U.isOpen.mem_nhds hx)) (by simp)

def boundary : Space (F := F) U p →ₗ[ℂ] (d (F := F) (p := p+1) U).ker :=
  (d (p := p) U).codRestrict _ (fun η ↦ d_square U η)

local instance : AddCommGroup (d (F := F) (p := p) U).ker :=
  (d (F := F) (p := p) U).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) U).ker :=
  (d (F := F) (p := p) U).ker.module

/-- Cohomology in degree p+1 of the actual exterior derivative. -/
abbrev PositiveCohomology (p : ℕ) :=
  (d (F := F) (p := p+1) U).ker ⧸ (boundary (F := F) (p := p) U).range

abbrev ZeroCohomology := (d (F := F) (p := 0) U).ker

end ANNS.OpenEuclideanForms
