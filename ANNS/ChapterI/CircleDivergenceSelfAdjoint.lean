module

public import ANNS.ChapterI.CircleNativeGarding
public import ANNS.ChapterI.CircleScalarResolvent

/-! # Variable-coefficient divergence operators are actually self-adjoint

For real-valued smooth a, `-D(a D)` has the proved formal symmetry. When
Re(a) is uniformly positive, the weak domain and the actual adjoint domain
are the same H² space. Its energy controls the first derivative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def divergenceCoefficients (a : smoothCircle) : Fin 3 → smoothCircle :=
  secondOrderCoefficients a (-smoothDerivative 1 a) 0

theorem smoothDivergence_action (a f : smoothCircle) :
    smoothOperator 2 (divergenceCoefficients a) f=
      -smoothDerivative 1 (smoothMultiplyLM a (smoothDerivative 1 f)) := by
  rw [divergenceCoefficients,smoothSecondOrder_divergence,neg_add_cancel]
  have hz (g : smoothCircle) : smoothMultiplyLM 0 g=0 := by
    apply smoothCircle_ext_lift
    intro t
    exact zero_mul _
  rw [hz,hz,add_zero,add_zero]

theorem smoothDivergence_pairing (a f g : smoothCircle) :
    inner ℂ (smoothL2 f) (smoothL2 (smoothOperator 2 (divergenceCoefficients a) g))=
      inner ℂ (smoothL2 (smoothDerivative 1 f)) (smoothL2 (smoothMultiplyLM a (smoothDerivative 1 g))) := by
  rw [smoothDivergence_action,map_neg,inner_neg_right,smoothDerivative_pairing]
  simp only [pow_one,neg_one_mul,neg_neg]

theorem smoothDivergence_symmetric (a : smoothCircle) (ha : smoothConjugate a=a) (f g : smoothCircle) :
    inner ℂ (smoothL2 (smoothOperator 2 (divergenceCoefficients a) f)) (smoothL2 g)=
      inner ℂ (smoothL2 f) (smoothL2 (smoothOperator 2 (divergenceCoefficients a) g)) := by
  have h := congrArg conj (smoothDivergence_pairing a g f)
  simp only [inner_conj_symm] at h
  rw [h,smoothDivergence_pairing,smoothL2_multiply,smoothL2_multiply,← ha,circleMultiplier_pairing]
  rw [ha]

theorem smoothL2_pairing_ext {f g : smoothCircle}
    (h : ∀ t : smoothCircle,inner ℂ (smoothL2 f) (smoothL2 t)=inner ℂ (smoothL2 g) (smoothL2 t)) : f=g := by
  apply smoothL2_injective
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have ht := h (f-g)
  rw [map_sub] at ht
  rw [inner_sub_left,ht,sub_self]

theorem smoothDivergence_formal (a : smoothCircle) (ha : smoothConjugate a=a) (f : smoothCircle) :
    scalarFormalAdjointTest 2 (divergenceCoefficients a) f=smoothOperator 2 (divergenceCoefficients a) f := by
  apply smoothL2_pairing_ext
  intro g
  rw [scalarFormalAdjoint_pairing,smoothDivergence_symmetric a ha]

theorem divergence_selfAdjoint (a : smoothCircle) (hr : smoothConjugate a=a)
    {d : ℝ} (hd : 0 < d) (ha : ∀ x,d ≤ (a.val x).re) :
    (circleScalarOperator 2 (divergenceCoefficients a)).adjoint=
      circleScalarOperator 2 (divergenceCoefficients a) :=
  circleScalarOperator_selfAdjoint 2 _ (secondOrder_leading_ne a _ _ hd ha) (smoothDivergence_formal a hr)

theorem smoothDivergence_energy_lower (a f : smoothCircle) (d : ℝ)
    (ha : ∀ x,d ≤ (a.val x).re) :
    d*‖smoothL2 (smoothDerivative 1 f)‖^2 ≤
      (inner ℂ (smoothL2 f) (smoothL2 (smoothOperator 2 (divergenceCoefficients a) f))).re := by
  rw [smoothDivergence_pairing]
  exact smoothMultiplier_energy_lower a (smoothDerivative 1 f) d ha

theorem smoothDivergence_kernel_iff (a f : smoothCircle) {d : ℝ} (hd : 0 < d)
    (ha : ∀ x,d ≤ (a.val x).re) :
    smoothOperator 2 (divergenceCoefficients a) f=0 ↔ smoothDerivative 1 f=0 := by
  constructor
  · intro hf
    have h := smoothDivergence_energy_lower a f d ha
    rw [hf,map_zero,inner_zero_right,Complex.zero_re] at h
    have hs : ‖smoothL2 (smoothDerivative 1 f)‖^2=0 :=
      (mul_eq_zero.mp (le_antisymm h (mul_nonneg hd.le (sq_nonneg _)))).resolve_left hd.ne'
    have hz : ‖smoothL2 (smoothDerivative 1 f)‖=0 := sq_eq_zero_iff.mp hs
    apply smoothL2_injective
    rw [map_zero]
    exact norm_eq_zero.mp hz
  · intro hf
    rw [smoothDivergence_action,hf,map_zero]
    change -(smoothDerivativeLM 1) 0=0
    rw [map_zero,neg_zero]

end ANNS.CircleSobolev
