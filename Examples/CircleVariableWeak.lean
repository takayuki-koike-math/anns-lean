module

public import ANNS.ChapterI.CircleScalarNativeGreen

/-! Downstream consumers starting in genuine L², with variable coefficients. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.Examples.CircleVariableWeak
open CircleSobolev CircleStandard
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)

example (u : CircleL2) (f : smoothCircle)
    (h : HasWeakScalarEquation (m+1) a u (smoothL2 f)) :
    ∃ g : smoothCircle,smoothL2 g=u ∧ smoothOperator (m+1) a g=f :=
  weakScalar_regular m a ha u f h

example : (circleScalarOperator (m+1) a).adjoint.domain=(circleScalarOperator (m+1) a).domain :=
  circleScalarOperator_adjoint_domain (m+1) a ha

example : (circleScalarOperator (m+1) a).adjoint=
    circleScalarOperator (m+1) (scalarFormalAdjointCoefficients (m+1) a) :=
  circleScalarOperator_adjoint (m+1) a ha

example : FiniteDimensional ℂ (circleScalarOperator (m+1) a).toFun.rangeᗮ :=
  circleScalarOperator_cokernel_finite m a ha

example (u : CircleL2) :
    (circleScalarGreen m a ha u,u-circleScalarResidual m a ha u) ∈ (circleScalarOperator (m+1) a).graph :=
  circleScalarGreen_solution m a ha u

example : IsCompactOperator (circleScalarGreen m a ha) := circleScalarGreen_compact m a ha

local notation "C₀" => bundleCover (2*Real.pi)
variable (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ ((C₀).chart j).source))

example (u v : CircleL2) : HasWeakScalarEquation (m+1) a u v ↔
    ∃ w : (C₀).SobolevSpace P (0+(m+1)),sobolevCircleL2 C₀ P (0+(m+1)) w=u ∧
      zeroFourierEquiv (sobolevFourierEquiv C₀ P 0
        ((C₀).differentialSobolev P (scalarBundleOperator (m+1) a) 0 w))=v :=
  weakScalar_iff_chart P (m+1) a ha u v

example : (C₀).SobolevSmoothRegularity P (scalarBundleOperator (m+1) a) :=
  scalarBundle_regular P m a ha

end ANNS.Examples.CircleVariableWeak
