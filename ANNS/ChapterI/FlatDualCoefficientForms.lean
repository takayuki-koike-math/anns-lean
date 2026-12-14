module

public import ANNS.ChapterI.FlatDualCoefficients
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # Standard dual coordinates on actual continuous alternating forms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.FlatDualCoefficients

def realCoordinates (r : ℕ) : StrongDual ℂ (Fin r → ℂ) ≃L[ℝ] (Fin r → ℂ) where
  toEquiv := (coordinates r).toEquiv
  map_add' := (coordinates r).map_add
  map_smul' z ℓ := ((coordinates r).toContinuousLinearMap.restrictScalars ℝ).map_smul z ℓ
  continuous_toFun := (coordinates r).continuous
  continuous_invFun := (coordinates r).symm.continuous

variable (T κ : Type*) [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] (r : ℕ)

def formEquiv : (T [⋀^κ]→L[ℝ] StrongDual ℂ (Fin r → ℂ)) ≃L[ℂ]
    (T [⋀^κ]→L[ℝ] (Fin r → ℂ)) where
  toEquiv := (realCoordinates r).continuousAlternatingMapCongrRight.toEquiv
  map_add' := (realCoordinates r).continuousAlternatingMapCongrRight.map_add
  map_smul' z η := by
    apply ContinuousAlternatingMap.ext
    intro v
    exact (coordinates r).map_smul z (η v)
  continuous_toFun := (realCoordinates r).continuousAlternatingMapCongrRight.continuous
  continuous_invFun := (realCoordinates r).continuousAlternatingMapCongrRight.symm.continuous

theorem formEquiv_apply (η : T [⋀^κ]→L[ℝ] StrongDual ℂ (Fin r → ℂ)) (v : κ → T) :
    formEquiv T κ r η v=coordinates r (η v) := rfl

theorem formEquiv_symm_apply (η : T [⋀^κ]→L[ℝ] (Fin r → ℂ)) (v : κ → T) :
    (formEquiv T κ r).symm η v=(coordinates r).symm (η v) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

theorem fderiv_formEquiv (η : E → E [⋀^Fin p]→L[ℝ] StrongDual ℂ (Fin r → ℂ)) {x : E}
    (hη : DifferentiableAt ℝ η x) (u : E) :
    fderiv ℝ (fun y ↦ formEquiv E (Fin p) r (η y)) x u=
      formEquiv E (Fin p) r (fderiv ℝ η x u) := by
  let e : (E [⋀^Fin p]→L[ℝ] StrongDual ℂ (Fin r → ℂ)) ≃L[ℝ]
      (E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) :=
    (realCoordinates r).continuousAlternatingMapCongrRight
  have hL := ContinuousLinearEquiv.hasFDerivAt (𝕜 := ℝ)
    (E := E [⋀^Fin p]→L[ℝ] StrongDual ℂ (Fin r → ℂ))
    (F := E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) (x := η x) e
  have H := (hL.comp x hη.hasFDerivAt).fderiv
  exact congrArg (fun L ↦ L u) H

theorem extDeriv_formEquiv (η : E → E [⋀^Fin p]→L[ℝ] StrongDual ℂ (Fin r → ℂ)) {x : E}
    (hη : DifferentiableAt ℝ η x) :
    extDeriv (fun y ↦ formEquiv E (Fin p) r (η y)) x=
      formEquiv E (Fin (p+1)) r (extDeriv η x) := by
  ext v i
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    formEquiv_apply,coordinates_apply,Finset.sum_apply,Pi.smul_apply,
    sum_apply,smul_apply,fderiv_formEquiv r η hη]

end ANNS.FlatDualCoefficients
