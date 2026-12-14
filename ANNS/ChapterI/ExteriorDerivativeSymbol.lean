module

public import ANNS.ChapterI.ExteriorContractionSymbol

/-! # I.8.60: the actual exterior derivative has exterior-multiplication symbol

The Leibniz formula is proved for mathlib's Frechet exterior derivative.
Its commutator with multiplication depends only on the differential of the
multiplier and the value of the form, with exactly the source's sign.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open ContinuousAlternatingMap

namespace ANNS.ExteriorSymbol

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

theorem extDeriv_variable_smul {f : E → ℝ} {a : E → E [⋀^Fin p]→L[ℝ] F} {x : E}
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    extDeriv (fun y ↦ f y • a y) x=
      wedge (fderiv ℝ f x) (a x)+f x • extDeriv a x := by
  rw [extDeriv,fderiv_fun_smul hf ha,alternatizeUncurryFin_add,
    alternatizeUncurryFin_smul]
  exact add_comm _ _

theorem extDeriv_commutator {f : E → ℝ} {a : E → E [⋀^Fin p]→L[ℝ] F} {x : E}
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    extDeriv (fun y ↦ f y • a y) x-f x • extDeriv a x=wedge (fderiv ℝ f x) (a x) := by
  rw [extDeriv_variable_smul hf ha,add_sub_cancel_right]

theorem extDeriv_linear_multiplier (ξ : E →L[ℝ] ℝ)
    {a : E → E [⋀^Fin p]→L[ℝ] F} {x : E} (ha : DifferentiableAt ℝ a x) :
    extDeriv (fun y ↦ ξ y • a y) x-ξ x • extDeriv a x=wedge ξ (a x) := by
  simpa only [ContinuousLinearMap.fderiv] using extDeriv_commutator ξ.differentiableAt ha

theorem extDeriv_symbol_test (ξ : E →L[ℝ] ℝ) (x : E)
    (a : E [⋀^Fin p]→L[ℝ] F) :
    extDeriv (fun y ↦ ξ (y-x) • a) x=wedge ξ a := by
  have hf : HasFDerivAt (fun y : E ↦ ξ (y-x)) ξ x := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using
      ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  rw [extDeriv,fderiv_smul_const hf.differentiableAt a,hf.fderiv]
  rfl

end ANNS.ExteriorSymbol
