module

public import ANNS.ChapterI.ExteriorTestDerivative
public import ANNS.ChapterI.DistributionExtension

/-! # The signed current differential on Euclidean test forms

The test degree is indexed separately from the current degree, so no truncated
natural subtraction is hidden in the type. The operator is the genuine strong
dual transpose of the proved continuous exterior derivative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace

namespace ANNS.ExteriorDerivative

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p q : ℕ) (U : Opens E)

def currentD : StrongDual ℂ (Tests E F (p+1) U) →L[ℂ] StrongDual ℂ (Tests E F p U) :=
  ((-1 : ℂ)^(q+1)) • Distribution.extend (testD E F p U)

theorem currentD_apply (T : StrongDual ℂ (Tests E F (p+1) U)) (η : Tests E F p U) :
    currentD E F p q U T η=(-1 : ℂ)^(q+1)*T (testD E F p U η) := rfl

theorem currentD_square (T : StrongDual ℂ (Tests E F (p+2) U)) :
    currentD E F p (q+1) U (currentD E F (p+1) q U T)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  rw [currentD_apply,currentD_apply,testD_square,map_zero,mul_zero,mul_zero]
  rfl

theorem currentD_comp_currentD :
    (currentD E F p (q+1) U).comp (currentD E F (p+1) q U)=0 := by
  apply ContinuousLinearMap.ext
  exact currentD_square E F p q U

end ANNS.ExteriorDerivative
