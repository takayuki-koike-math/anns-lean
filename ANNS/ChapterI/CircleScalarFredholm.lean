module

public import ANNS.ChapterI.CircleScalarAdjoint
public import ANNS.ChapterI.SelfAdjointDecomposition

/-! # Actual L² Fredholm consequences for circle scalar elliptic operators

The actual partial operator has a finite kernel, closed range and a finite
orthogonal cokernel. Formal symmetry gives the actual orthogonal decomposition.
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

def circleScalarOutput (m : ℕ) (a : Fin (m+1) → smoothCircle) : Space (0+m) →L[ℂ] CircleL2 :=
  zeroFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp (sobolevOperator 0 m a)

theorem circleScalarOutput_estimate (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    ∃ c : ℝ,0 < c ∧ EllipticEstimate.Estimate (toCircleL2 (0+(m+1))) (circleScalarOutput (m+1) a) c := by
  obtain ⟨c,hc,hb⟩ := scalarElliptic_apriori 0 m a ha
  refine ⟨c,hc,?_⟩
  intro w
  change ‖w‖ ≤ c*(‖zeroFourierEquiv (sobolevOperator 0 (m+1) a w)‖+
    ‖zeroFourierEquiv (lower (Nat.zero_le (0+(m+1))) w)‖)
  rw [zeroFourierEquiv.norm_map,zeroFourierEquiv.norm_map]
  exact hb w

theorem circleScalarOperator_range_closed (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    IsClosed ((circleScalarOperator (m+1) a).toFun.range : Set CircleL2) := by
  obtain ⟨c,hc,hb⟩ := circleScalarOutput_estimate m a ha
  change IsClosed ((EllipticEstimate.realization (toCircleL2 (0+(m+1)))
    (circleScalarOutput (m+1) a)).toFun.range : Set CircleL2)
  rw [EllipticEstimate.realization_range _ _ (toCircleL2_injective _)]
  exact EllipticEstimate.range_closed _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) hc.le hb

theorem circleScalarOperator_kernel_finite (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    FiniteDimensional ℂ (circleScalarOperator (m+1) a).ker := by
  obtain ⟨c,hc,hb⟩ := circleScalarOutput_estimate m a ha
  change FiniteDimensional ℂ (EllipticEstimate.realization (toCircleL2 (0+(m+1)))
    (circleScalarOutput (m+1) a)).ker
  rw [EllipticEstimate.realization_kernel _ _ (toCircleL2_injective _)]
  exact EllipticEstimate.finiteDimensional_ambientKernel _ _
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) hc.le hb

theorem circleScalarOperator_cokernel_finite (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    FiniteDimensional ℂ (circleScalarOperator (m+1) a).toFun.rangeᗮ := by
  rw [← Operator.ker_adjoint _ (circleScalarOperator_dense (m+1) a),circleScalarOperator_adjoint _ _ ha]
  exact circleScalarOperator_kernel_finite m _ (scalarFormalAdjointCoefficients_elliptic (m+1) a ha)

theorem circleScalarOperator_range_eq_adjoint_orthogonal (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    (circleScalarOperator (m+1) a).toFun.range=(circleScalarOperator (m+1) a).adjoint.kerᗮ := by
  rw [Operator.ker_adjoint _ (circleScalarOperator_dense (m+1) a),Submodule.orthogonal_orthogonal_eq_closure]
  exact SetLike.coe_injective (circleScalarOperator_range_closed m a ha).closure_eq.symm

theorem circleScalarOperator_complement_estimate (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    ∃ c : ℝ,0 < c ∧ ∀ w : Space (0+(m+1)),
      toCircleL2 (0+(m+1)) w ∈ (circleScalarOperator (m+1) a).kerᗮ →
        ‖w‖ ≤ c*‖circleScalarOutput (m+1) a w‖ := by
  obtain ⟨c,hc,hb⟩ := circleScalarOutput_estimate m a ha
  have h := EllipticEstimate.complement_coercive (toCircleL2 (0+(m+1)))
    (circleScalarOutput (m+1) a) (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) hc.le hb
  change ∃ d : ℝ,0 < d ∧ ∀ w : Space (0+(m+1)),
    toCircleL2 (0+(m+1)) w ∈ (EllipticEstimate.realization (toCircleL2 (0+(m+1)))
      (circleScalarOutput (m+1) a)).kerᗮ → ‖w‖ ≤ d*‖circleScalarOutput (m+1) a w‖
  rwa [EllipticEstimate.realization_kernel _ _ (toCircleL2_injective _)]

theorem circleScalarOperator_decomposition (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)
    (hformal : ∀ f : smoothCircle,scalarFormalAdjointTest (m+1) a f=smoothOperator (m+1) a f)
    (u : CircleL2) :
    ∃ k ∈ (circleScalarOperator (m+1) a).ker,
      ∃ r ∈ (circleScalarOperator (m+1) a).toFun.range,k+r=u :=
  Operator.selfAdjoint_decomposition _ (circleScalarOperator_dense (m+1) a)
    (circleScalarOperator_closed m a ha) (circleScalarOperator_selfAdjoint (m+1) a ha hformal)
    (circleScalarOperator_range_closed m a ha) u

end ANNS.CircleSobolev
