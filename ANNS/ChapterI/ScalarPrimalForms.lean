module

public import ANNS.ChapterI.ScalarLineForms
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # Rank-one primal tangent forms and literal complex scalar forms

The comparison evaluates the single coefficient. Its inverse is the
constant one-coordinate vector, and both maps are continuous and linear.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.ScalarPrimalForms

def coefficientEquiv : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
def coefficientRealEquiv : (Fin 1 → ℂ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ

variable (T κ : Type*) [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]

def formEquiv : (T [⋀^κ]→L[ℝ] (Fin 1 → ℂ)) ≃L[ℂ] (T [⋀^κ]→L[ℝ] ℂ) where
  toEquiv := coefficientRealEquiv.continuousAlternatingMapCongrRight.toEquiv
  map_add' := coefficientRealEquiv.continuousAlternatingMapCongrRight.map_add
  map_smul' _ _ := by ext v; rfl
  continuous_toFun := coefficientRealEquiv.continuousAlternatingMapCongrRight.continuous
  continuous_invFun := coefficientRealEquiv.continuousAlternatingMapCongrRight.symm.continuous

theorem formEquiv_apply (η : T [⋀^κ]→L[ℝ] (Fin 1 → ℂ)) (v : κ → T) :
    formEquiv T κ η v=η v 0 := rfl

theorem formEquiv_symm_apply (η : T [⋀^κ]→L[ℝ] ℂ) (v : κ → T) (i : Fin 1) :
    (formEquiv T κ).symm η v i=η v := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

theorem fderiv_formEquiv (η : E → E [⋀^Fin p]→L[ℝ] (Fin 1 → ℂ)) {x : E}
    (hη : DifferentiableAt ℝ η x) (u : E) :
    fderiv ℝ (fun y ↦ formEquiv E (Fin p) (η y)) x u=
      formEquiv E (Fin p) (fderiv ℝ η x u) := by
  have H := (((formEquiv E (Fin p)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp x
    hη.hasFDerivAt).fderiv
  exact congrArg (fun L ↦ L u) H

theorem extDeriv_formEquiv (η : E → E [⋀^Fin p]→L[ℝ] (Fin 1 → ℂ)) {x : E}
    (hη : DifferentiableAt ℝ η x) :
    extDeriv (fun y ↦ formEquiv E (Fin p) (η y)) x=
      formEquiv E (Fin (p+1)) (extDeriv η x) := by
  ext v
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    formEquiv_apply,Finset.sum_apply,Pi.smul_apply,fderiv_formEquiv η hη]

end ANNS.ScalarPrimalForms
