module

public import ANNS.ChapterI.ExteriorTestDerivative
public import ANNS.ChapterI.SmoothFieldPostcomp
public import ANNS.ChapterI.DistributionExtension

/-! # Exterior differentiation of all smooth Euclidean forms and compact currents -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function
open scoped ContDiff

namespace ANNS.ExteriorDerivative

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p : ℕ)

abbrev SmoothForms := SmoothFields.Space E (E [⋀^Fin p]→L[ℝ] F)

def smoothD : SmoothForms E F p →L[ℂ] SmoothForms E F (p+1) :=
  (SmoothFields.postcompCLM E (alternation E F p)).comp
    (SmoothFields.fderivCLM E (E [⋀^Fin p]→L[ℝ] F))

theorem smoothD_apply (η : SmoothForms E F p) (x : E) :
    (smoothD E F p η).val x=extDeriv (η.val : E → E [⋀^Fin p]→L[ℝ] F) x := rfl

theorem smoothD_square (η : SmoothForms E F p) :
    smoothD E F (p+1) (smoothD E F p η)=0 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact extDeriv_extDeriv_apply (SmoothFields.smooth E _ η).contDiffAt (by simp)

def compactCurrentD (q : ℕ) :
    StrongDual ℂ (SmoothForms E F (p+1)) →L[ℂ] StrongDual ℂ (SmoothForms E F p) :=
  ((-1 : ℂ)^(q+1)) • Distribution.extend (smoothD E F p)

theorem compactCurrentD_apply (q : ℕ) (T : StrongDual ℂ (SmoothForms E F (p+1)))
    (η : SmoothForms E F p) :
    compactCurrentD E F p q T η=(-1 : ℂ)^(q+1)*T (smoothD E F p η) := rfl

theorem compactCurrentD_square (q : ℕ) (T : StrongDual ℂ (SmoothForms E F (p+2))) :
    compactCurrentD E F p (q+1) (compactCurrentD E F (p+1) q T)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  rw [compactCurrentD_apply,compactCurrentD_apply,smoothD_square,map_zero,mul_zero,mul_zero]
  rfl

end ANNS.ExteriorDerivative
