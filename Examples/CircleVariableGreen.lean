module

public import ANNS.ChapterI.CircleScalarNativeGreen

/-! Consumers of continuous Green solutions in the actual native Fréchet topology. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.Examples.CircleVariableGreen
open CircleSobolev CircleStandard
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))
    (m : ℕ) (a : Fin (m+2) → smoothCircle) (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)

example : IsClosed ((familyScalar C (m+1) a).range : Set C.compatible) :=
  familyScalar_range_closed C m a ha

example (s : C.compatible) :
    familyScalar C (m+1) a (familyGreen C m a ha s)+familyResidual C m a ha (familyL2 C s)=s := by
  rw [familyGreen_correct]
  abel

example : Continuous (familyGreen C m a ha) := (familyGreen C m a ha).continuous

example : Continuous (familyResidual C m a ha) := (familyResidual C m a ha).continuous

example (u : CircleL2) :
    familyScalar C (m+1) (scalarFormalAdjointCoefficients (m+1) a) (familyResidual C m a ha u)=0 :=
  familyResidual_kernel C m a ha u

example (hformal : ∀ f : smoothCircle,scalarFormalAdjointTest (m+1) a f=smoothOperator (m+1) a f)
    (s : C.compatible) :
    ∃ k b : C.compatible,k ∈ (familyScalar C (m+1) a).ker ∧
      b ∈ (familyScalar C (m+1) a).range ∧ k+b=s ∧ inner ℂ (familyL2 C k) (familyL2 C b)=0 :=
  familyScalar_selfAdjoint_decomposition C m a ha hformal s

end ANNS.Examples.CircleVariableGreen
