module

public import ANNS.ChapterI.ConnectionPullback
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! # Smoothness of the actual pullback of differential forms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff

namespace ANNS.FormPullback

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℕ}

def pullback (f : E' → E) (η : E → E [⋀^Fin p]→L[ℝ] F) :
    E' → E' [⋀^Fin p]→L[ℝ] F :=
  fun y ↦ (η (f y)).compContinuousLinearMap (fderiv ℝ f y)

theorem compContinuousLinearMap_smooth :
    ContDiff ℝ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (E' →L[ℝ] E) → (E [⋀^Fin p]→L[ℝ] F) →L[ℝ] (E' [⋀^Fin p]→L[ℝ] F)) := by
  rw [← contDiffOn_univ]
  exact (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn

theorem pullback_smooth (f : E' → E) (η : E → E [⋀^Fin p]→L[ℝ] F)
    {U : Set E'} {V : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hη : ContDiffOn ℝ ∞ η V) (hUV : MapsTo f U V) :
    ContDiffOn ℝ ∞ (pullback f η) U := by
  exact ((compContinuousLinearMap_smooth (E := E) (E' := E') (F := F) (p := p)).comp_contDiffOn
    (hf.fderiv_of_isOpen hU (by simp))).clm_apply
    (hη.comp hf hUV)

theorem pullback_extDeriv (f : E' → E) (η : E → E [⋀^Fin p]→L[ℝ] F) {x : E'}
    (hη : DifferentiableAt ℝ η (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    extDeriv (pullback f η) x=pullback f (extDeriv η) x :=
  extDeriv_pullback hη hf (by simp)

end ANNS.FormPullback
