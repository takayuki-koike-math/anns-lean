module

public import ANNS.ChapterI.ScalarPrimalForms

/-! # Finite complex coefficient vectors as scalar alternating components -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.ScalarVectorForms

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r p : ℕ)

def componentEquiv : (E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) ≃L[ℂ] (Fin r → E [⋀^Fin p]→L[ℝ] ℂ) where
  toEquiv := (ContinuousAlternatingMap.piLIE ℝ E (ι := Fin p) (F := fun _ : Fin r ↦ ℂ)).symm.toEquiv
  map_add' _ _ := by funext i; ext v; rfl
  map_smul' _ _ := by funext i; ext v; rfl
  continuous_toFun := (ContinuousAlternatingMap.piLIE ℝ E (ι := Fin p) (F := fun _ : Fin r ↦ ℂ)).symm.continuous
  continuous_invFun := (ContinuousAlternatingMap.piLIE ℝ E (ι := Fin p) (F := fun _ : Fin r ↦ ℂ)).continuous

def component (i : Fin r) : (E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) →L[ℂ] (E [⋀^Fin p]→L[ℝ] ℂ) :=
  (ContinuousLinearMap.proj i).comp (componentEquiv E r p).toContinuousLinearMap

theorem component_apply (i : Fin r) (η : E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) (v : Fin p → E) :
    component E r p i η v=η v i := rfl

theorem componentEquiv_symm_apply (η : Fin r → E [⋀^Fin p]→L[ℝ] ℂ) (v : Fin p → E) (i : Fin r) :
    (componentEquiv E r p).symm η v i=η i v := rfl

theorem fderiv_component (i : Fin r) (η : E → E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) {x : E}
    (hη : DifferentiableAt ℝ η x) (u : E) :
    fderiv ℝ (fun y ↦ component E r p i (η y)) x u=component E r p i (fderiv ℝ η x u) := by
  have H := (((component E r p i).restrictScalars ℝ).hasFDerivAt.comp x hη.hasFDerivAt).fderiv
  exact congrArg (fun L ↦ L u) H

theorem extDeriv_component (i : Fin r) (η : E → E [⋀^Fin p]→L[ℝ] (Fin r → ℂ)) {x : E}
    (hη : DifferentiableAt ℝ η x) :
    extDeriv (fun y ↦ component E r p i (η y)) x=component E r (p+1) i (extDeriv η x) := by
  ext v
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    component_apply,Finset.sum_apply,Pi.smul_apply,fderiv_component E r p i η hη]

end ANNS.ScalarVectorForms
