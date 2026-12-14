module

public import ANNS.ChapterI.CircleScalarFredholm
public import ANNS.ChapterI.EllipticGreen

/-! # Compact Green operators for all positive-order scalar circle elliptic operators

The estimates and compactness required by the general construction are proved
here. The Green operator solves the projected equation; the residual belongs
to the actual adjoint kernel, and the solution is orthogonal to the kernel.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical InnerProductSpace

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (m : ℕ) (a : Fin (m+2) → smoothCircle) (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)

def circleScalarBound : ℝ := (circleScalarOutput_estimate m a ha).choose

theorem circleScalarBound_pos : 0 < circleScalarBound m a ha :=
  (circleScalarOutput_estimate m a ha).choose_spec.1

theorem circleScalarBound_estimate : EllipticEstimate.Estimate (toCircleL2 (0+(m+1)))
    (circleScalarOutput (m+1) a) (circleScalarBound m a ha) :=
  (circleScalarOutput_estimate m a ha).choose_spec.2

def circleScalarRangeProjection : CircleL2 →L[ℂ] (circleScalarOutput (m+1) a).range :=
  EllipticEstimate.rangeProjection _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha)

def circleScalarGreenLift : CircleL2 →L[ℂ] Space (0+(m+1)) :=
  EllipticEstimate.greenLift _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha)

def circleScalarGreen : CircleL2 →L[ℂ] CircleL2 :=
  (toCircleL2 (0+(m+1))).comp (circleScalarGreenLift m a ha)

def circleScalarResidual : CircleL2 →L[ℂ] CircleL2 :=
  ContinuousLinearMap.id ℂ CircleL2-
    (circleScalarOutput (m+1) a).range.subtypeL.comp (circleScalarRangeProjection m a ha)

theorem circleScalarGreen_compact : IsCompactOperator (circleScalarGreen m a ha) :=
  (toCircleL2_compact (by omega : 0 < 0+(m+1))).comp_clm (circleScalarGreenLift m a ha)

theorem circleScalarGreenLift_correct (u : CircleL2) :
    circleScalarOutput (m+1) a (circleScalarGreenLift m a ha u)=(circleScalarRangeProjection m a ha u).val :=
  EllipticEstimate.greenLift_correct _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha) u

theorem circleScalarGreen_graph (u : CircleL2) :
    (circleScalarGreen m a ha u,(circleScalarRangeProjection m a ha u).val) ∈
      (circleScalarOperator (m+1) a).graph :=
  EllipticEstimate.green_graph _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha) u

theorem circleScalarGreen_complement (u : CircleL2) :
    circleScalarGreen m a ha u ∈ (circleScalarOperator (m+1) a).kerᗮ := by
  change toCircleL2 (0+(m+1)) (circleScalarGreenLift m a ha u) ∈
    (EllipticEstimate.realization (toCircleL2 (0+(m+1))) (circleScalarOutput (m+1) a)).kerᗮ
  rw [EllipticEstimate.realization_kernel _ _ (toCircleL2_injective _)]
  exact EllipticEstimate.greenLift_complement _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha) u

theorem circleScalarResidual_adjoint_kernel (u : CircleL2) :
    circleScalarResidual m a ha u ∈ (circleScalarOperator (m+1) a).adjoint.ker := by
  rw [Operator.ker_adjoint _ (circleScalarOperator_dense (m+1) a)]
  change u-(circleScalarRangeProjection m a ha u).val ∈
    (EllipticEstimate.realization (toCircleL2 (0+(m+1))) (circleScalarOutput (m+1) a)).toFun.rangeᗮ
  rw [EllipticEstimate.realization_range _ _ (toCircleL2_injective _)]
  exact EllipticEstimate.rangeProjection_residual _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha) u

theorem circleScalarGreen_solution (u : CircleL2) :
    (circleScalarGreen m a ha u,u-circleScalarResidual m a ha u) ∈ (circleScalarOperator (m+1) a).graph := by
  have he : u-circleScalarResidual m a ha u=(circleScalarRangeProjection m a ha u).val := by
    change u-(u-(circleScalarRangeProjection m a ha u).val)=_
    abel
  rw [he]
  exact circleScalarGreen_graph m a ha u

theorem circleScalarGreen_on_range (u : (circleScalarOutput (m+1) a).range) :
    (circleScalarGreen m a ha u.val,u.val) ∈ (circleScalarOperator (m+1) a).graph :=
  EllipticEstimate.green_on_range_graph _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha) u

end ANNS.CircleSobolev
