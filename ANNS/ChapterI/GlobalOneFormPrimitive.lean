module

public import ANNS.ChapterI.ZeroFormConstancy

/-! # A scalar primitive for an actual globally closed one-form

This extracts the degree-zero coefficient from the proved radial homotopy.
Its Frechet derivative is the original one-form, with no coordinate choice.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function ContinuousAlternatingMap
open scoped ContDiff

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def scalarPrimitive (η : E → E [⋀^Fin 1]→L[ℝ] F) (x : E) : F :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).symm (radialPrimitive η x)

omit [CompleteSpace F] in
theorem scalarPrimitive_form (η : E → E [⋀^Fin 1]→L[ℝ] F) (x : E) :
    constOfIsEmpty ℝ E (Fin 0) (scalarPrimitive η x)=radialPrimitive η x :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).apply_symm_apply _

omit [CompleteSpace F] in
theorem scalarPrimitive_smooth {η : E → E [⋀^Fin 1]→L[ℝ] F} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (scalarPrimitive η) :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiffOn_univ.mp (radialPrimitive_smooth isOpen_univ (convex_univ.starConvex (mem_univ 0)) hη.contDiffOn))

theorem scalarPrimitive_fderiv {η : E → E [⋀^Fin 1]→L[ℝ] F} (hη : ContDiff ℝ ∞ η)
    (hc : ∀ x,extDeriv η x=0) (x v : E) :
    fderiv ℝ (scalarPrimitive η) x v=η x (fun _ ↦ v) := by
  have hd := radialPrimitive_d isOpen_univ (convex_univ.starConvex (mem_univ 0)) hη.contDiffOn
    (fun x _ ↦ hc x) (mem_univ x)
  have he : (fun y ↦ constOfIsEmpty ℝ E (Fin 0) (scalarPrimitive η y))=radialPrimitive η :=
    funext (scalarPrimitive_form η)
  rw [← he,extDeriv_constOfIsEmpty] at hd
  exact congrArg (fun a : E [⋀^Fin 1]→L[ℝ] F ↦ a (fun _ ↦ v)) hd

end ANNS.FormHomotopy
