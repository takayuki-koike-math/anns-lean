module

public import ANNS.ChapterI.OpenEuclideanForms

/-! # Scalar functions and degree-zero forms on an open domain

These comparisons use the actual Frechet and exterior derivatives, including
the local normalization to zero outside the domain.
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

def zeroCoefficient (η : Space (F := F) U 0) (x : E) : F :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).symm (η x)

theorem zeroCoefficient_form (η : Space (F := F) U 0) (x : E) :
    constOfIsEmpty ℝ E (Fin 0) (zeroCoefficient U η x)=η x :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).apply_symm_apply _

theorem zeroCoefficient_smooth (η : Space (F := F) U 0) : ContDiffOn ℝ ∞ (zeroCoefficient U η) U :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn (smooth U η)

theorem d_zeroCoefficient (η : Space (F := F) U 0) {x : E} (hx : x ∈ U) (v : E) :
    d U η x (fun _ ↦ v)=fderiv ℝ (zeroCoefficient U η) x v := by
  rw [d_apply_mem U η hx]
  have he : (fun y ↦ constOfIsEmpty ℝ E (Fin 0) (zeroCoefficient U η y))=(η : E → _) :=
    funext (zeroCoefficient_form U η)
  rw [← he,extDeriv_constOfIsEmpty]
  rfl

def functionForm (f : E → F) (hf : ContDiffOn ℝ ∞ f U) : Space (F := F) U 0 :=
  pack U (fun x ↦ constOfIsEmpty ℝ E (Fin 0) (f x))
    ((constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hf)

theorem d_functionForm (f : E → F) (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (v : E) :
    d U (functionForm U f hf) x (fun _ ↦ v)=fderiv ℝ f x v := by
  rw [d_apply_mem U _ hx]
  change extDeriv (pack U _ _ : E → _) x (fun _ ↦ v)=_
  rw [(pack_eventuallyEq U _ _ hx).extDeriv_eq,extDeriv_constOfIsEmpty]
  rfl

end ANNS.OpenEuclideanForms
