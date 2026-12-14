module

public import ANNS.ChapterI.CircleDivergenceL2

/-! Downstream variable-coefficient solvability, coercive energy and spectral gap. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
open scoped Classical ComplexConjugate

namespace ANNS.Examples.CircleVariableEnergy
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (a : smoothCircle) (hr : smoothConjugate a=a) {d : ℝ}
    (hd : 0 < d) (ha : ∀ x,d ≤ (a.val x).re)

example (f : smoothCircle) (hf : averageLM f=0) :
    ∃! g : smoothCircle,averageLM g=0 ∧
      -smoothDerivative 1 (smoothMultiplyLM a (smoothDerivative 1 g))=f := by
  simpa only [← smoothDivergence_action] using existsUnique_smoothDivergence a hr hd ha f hf

example (u : CircleL2) :
    u ∈ (circleScalarOperator 2 (divergenceCoefficients a)).toFun.range ↔ circleAverage u=0 := by
  rw [circleDivergence_range a hr hd ha]
  rfl

example : ∃ ε : ℝ,0 < ε ∧ ∀ z : ℂ,‖z‖ < ε →
    ∀ w : circleScalarComplement 1 (divergenceCoefficients a),
      circleScalarOutput 2 (divergenceCoefficients a) w.val=z • toCircleL2 2 w.val → w=0 :=
  circleScalar_reduced_eigenvalue_gap 1 (divergenceCoefficients a)
    (secondOrder_leading_ne a (-smoothDerivative 1 a) 0 hd ha) (smoothDivergence_formal a hr)

example (b c : smoothCircle) :
    ∃ cP CP : ℝ,0 < cP ∧ 0 < CP ∧ ∀ f : smoothCircle,
      cP*‖smoothFourierLM 1 f‖^2 ≤
        (inner ℂ (smoothL2 f) (smoothL2 (smoothOperator 2 (secondOrderCoefficients a b c) f))).re+
          CP*‖smoothL2 f‖^2 := scalar_secondOrder_garding a b c hd ha

end ANNS.Examples.CircleVariableEnergy
