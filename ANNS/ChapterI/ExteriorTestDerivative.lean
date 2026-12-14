module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import ANNS.ChapterI.ExteriorPairing

/-! # Exterior differentiation on the actual test-form LF space

The operator is mathlib's `extDeriv`, with its unnormalized alternating sum.
Continuity uses the genuine LF derivative and continuous linear postcomposition.
No derivative continuity, locality or square-zero hypothesis is introduced.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.ExteriorDerivative

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p : ℕ)

def alternation : (E →L[ℝ] E [⋀^Fin p]→L[ℝ] F) →L[ℂ] E [⋀^Fin (p+1)]→L[ℝ] F where
  toFun := ContinuousAlternatingMap.alternatizeUncurryFin
  map_add' := ContinuousAlternatingMap.alternatizeUncurryFin_add
  map_smul' := ContinuousAlternatingMap.alternatizeUncurryFin_smul
  cont := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).continuous

theorem contDiff_extDeriv {η : E → E [⋀^Fin p]→L[ℝ] F} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (extDeriv η) :=
  (alternation E F p).restrictScalars ℝ |>.contDiff.comp (hη.fderiv_right (by simp))

theorem contDiffOn_extDeriv {U : Set E} (hU : IsOpen U)
    {η : E → E [⋀^Fin p]→L[ℝ] F} (hη : ContDiffOn ℝ ∞ η U) :
    ContDiffOn ℝ ∞ (extDeriv η) U :=
  (alternation E F p).restrictScalars ℝ |>.contDiff.comp_contDiffOn
    (hη.fderiv_of_isOpen hU (by simp))

theorem tsupport_extDeriv_subset (η : E → E [⋀^Fin p]→L[ℝ] F) :
    tsupport (extDeriv η) ⊆ tsupport η :=
  (tsupport_comp_subset (map_zero (alternation E F p)) (fderiv ℝ η)).trans
    (tsupport_fderiv_subset ℝ)

abbrev Tests (U : Opens E) := TestFunction U (E [⋀^Fin p]→L[ℝ] F) ⊤

def testD (U : Opens E) : Tests E F p U →L[ℂ] Tests E F (p+1) U :=
  (TestFunction.postcompCLM (alternation E F p)).comp (TestFunction.fderivCLM ℂ ⊤ ⊤)

theorem testD_apply (U : Opens E) (η : Tests E F p U) (x : E) :
    testD E F p U η x=extDeriv (η : E → E [⋀^Fin p]→L[ℝ] F) x := by
  change alternation E F p (TestFunction.fderivCLM ℂ ⊤ ⊤ η x)=_
  rw [TestFunction.fderivCLM_apply_of_le η (by simp)]
  rfl

theorem testD_support (U : Opens E) (η : Tests E F p U) :
    tsupport (testD E F p U η) ⊆ tsupport η := by
  have he : (testD E F p U η : E → E [⋀^Fin (p+1)]→L[ℝ] F)=extDeriv η :=
    funext (testD_apply E F p U η)
  rw [he]
  exact tsupport_extDeriv_subset E F p η

theorem testD_square (U : Opens E) (η : Tests E F p U) :
    testD E F (p+1) U (testD E F p U η)=0 := by
  apply TestFunction.ext
  intro x
  rw [testD_apply]
  have he : (testD E F p U η : E → E [⋀^Fin (p+1)]→L[ℝ] F)=extDeriv η :=
    funext (testD_apply E F p U η)
  rw [he]
  exact extDeriv_extDeriv_apply η.contDiff.contDiffAt (by simp)

theorem testD_comp_testD (U : Opens E) :
    (testD E F (p+1) U).comp (testD E F p U)=0 := by
  apply ContinuousLinearMap.ext
  exact testD_square E F p U

end ANNS.ExteriorDerivative
