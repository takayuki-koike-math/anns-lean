module

public import ANNS.ChapterI.CircleScalarNativeGreen
public import ANNS.ChapterI.EllipticResolvent

/-! # The reduced resolvent for variable-coefficient circle operators

For every positive-order scalar elliptic circle operator with proved formal
symmetry, a complex neighborhood of zero lies in the resolvent of its
restriction to the orthogonal kernel complement. The bounded inverse lands
in the actual Sobolev domain. No spectrum or domain assertion is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)
    (hformal : ∀ f : smoothCircle,scalarFormalAdjointTest (m+1) a f=smoothOperator (m+1) a f)

def circleScalarComplement : Submodule ℂ (Space (0+(m+1))) :=
  EllipticEstimate.complement (toCircleL2 (0+(m+1))) (circleScalarOutput (m+1) a)

def circleScalarComplementInclusion : circleScalarComplement m a →L[ℂ] (circleScalarOutput (m+1) a).range :=
  EllipticEstimate.complementInclusion _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha) (circleScalarOperator_dense (m+1) a)
    (circleScalarOperator_selfAdjoint (m+1) a ha hformal)

include ha hformal in
theorem circleScalar_reduced_resolvent :
    ∃ ε : ℝ,0 < ε ∧ ∀ z : ℂ,‖z‖ < ε →
      ∃ R : (circleScalarOutput (m+1) a).range →L[ℂ] circleScalarComplement m a,
        (∀ y,circleScalarOutput (m+1) a (R y).val-z • toCircleL2 (0+(m+1)) (R y).val=y.val) ∧
        (∀ w : circleScalarComplement m a,
          R ((EllipticEstimate.complementRangeMap (toCircleL2 (0+(m+1))) (circleScalarOutput (m+1) a)) w-
            z • circleScalarComplementInclusion m a ha hformal w)=w) :=
  EllipticEstimate.exists_reduced_resolvent _ _ (toCircleL2_injective _)
    (toCircleL2_compact (by omega : 0 < 0+(m+1))) (circleScalarBound_pos m a ha).le
    (circleScalarBound_estimate m a ha) (circleScalarOperator_dense (m+1) a)
    (circleScalarOperator_selfAdjoint (m+1) a ha hformal)

include ha hformal in
theorem circleScalar_reduced_eigenvalue_gap :
    ∃ ε : ℝ,0 < ε ∧ ∀ z : ℂ,‖z‖ < ε → ∀ w : circleScalarComplement m a,
      circleScalarOutput (m+1) a w.val=z • toCircleL2 (0+(m+1)) w.val → w=0 := by
  obtain ⟨ε,hε,he⟩ := circleScalar_reduced_resolvent m a ha hformal
  refine ⟨ε,hε,?_⟩
  intro z hz w hw
  obtain ⟨R,_,hR⟩ := he z hz
  have heq : (EllipticEstimate.complementRangeMap (toCircleL2 (0+(m+1)))
      (circleScalarOutput (m+1) a)) w-z • circleScalarComplementInclusion m a ha hformal w=0 := by
    apply Subtype.ext
    exact sub_eq_zero.mpr hw
  have h := hR w
  rw [heq,map_zero] at h
  exact h.symm

end ANNS.CircleSobolev

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem familyScalar_kernel_complement_closed
    (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))
    (m : ℕ) (a : Fin (m+1) → smoothCircle) :
    IsClosed {s : C.compatible | familyL2 C s ∈ (circleScalarOperator m a).kerᗮ} :=
  (circleScalarOperator m a).ker.isClosed_orthogonal.preimage (familyL2 C).continuous

end ANNS.CircleStandard
