module

public import ANNS.ChapterI.CircleMultiplierAdjoint
public import ANNS.ChapterI.CircleEllipticRegularity

/-! # Variable-coefficient first-order weak equations on actual circle L²

The weak expression is the actual formal-adjoint smooth test for a D+b.
Testing after multiplication by the conjugate reciprocal of a nowhere-zero
leading coefficient reduces it to the proved maximal weak derivative domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def firstOrderAdjointTest (a b : smoothCircle) : smoothCircle →ₗ[ℂ] smoothCircle :=
  -((smoothDerivativeLM 1).comp (smoothMultiplyLM (smoothConjugate a)))+
    smoothMultiplyLM (smoothConjugate b)

def HasWeakFirstOrder (a b : smoothCircle) (u v : CircleL2) : Prop :=
  ∀ f : smoothCircle,inner ℂ (smoothL2 (firstOrderAdjointTest a b f)) u=
    inner ℂ (smoothL2 f) v

theorem firstOrderAdjointTest_pairing (a b f : smoothCircle) (u : CircleL2) :
    inner ℂ (smoothL2 (firstOrderAdjointTest a b f)) u=
      -inner ℂ (smoothL2 (smoothDerivative 1 (smoothMultiplyLM (smoothConjugate a) f))) u+
        inner ℂ (smoothL2 f) (circleMultiplier b u) := by
  change inner ℂ (smoothL2 (-smoothDerivative 1 (smoothMultiplyLM (smoothConjugate a) f)+
    smoothMultiplyLM (smoothConjugate b) f)) u=_
  rw [map_add,map_neg,inner_add_left,inner_neg_left,smoothL2_multiply,circleMultiplier_pairing]

theorem weakFirstOrder_iff_derivative (a b : smoothCircle) (ha : ∀ x,a.val x ≠ 0)
    (u v : CircleL2) : HasWeakFirstOrder a b u v ↔
      HasWeakCircleDerivative 1 u (circleMultiplier (reciprocal a ha) (v-circleMultiplier b u)) := by
  constructor
  · intro h f
    let g := smoothMultiplyLM (smoothConjugate (reciprocal a ha)) f
    have H := h g
    rw [firstOrderAdjointTest_pairing] at H
    have hg : smoothMultiplyLM (smoothConjugate a) g=f :=
      smoothConjugate_reciprocal_cancel a ha f
    rw [hg] at H
    rw [← smoothL2_eq_toLp,← smoothL2_eq_toLp]
    change inner ℂ (smoothL2 f) (circleMultiplier (reciprocal a ha) (v-circleMultiplier b u))=
      (-1 : ℂ)^1*inner ℂ (smoothL2 (smoothDerivative 1 f)) u
    rw [← circleMultiplier_pairing,← smoothL2_multiply,inner_sub_right]
    change inner ℂ (smoothL2 g) v-inner ℂ (smoothL2 g) (circleMultiplier b u)=_
    simp only [pow_one,neg_one_mul]
    linear_combination -H
  · intro h f
    have H := h (smoothMultiplyLM (smoothConjugate a) f)
    rw [← smoothL2_eq_toLp,← smoothL2_eq_toLp,smoothL2_multiply,circleMultiplier_pairing,
      circleMultiplier_reciprocal_right,inner_sub_right] at H
    rw [firstOrderAdjointTest_pairing]
    simp only [pow_one,neg_one_mul] at H
    linear_combination -H

theorem weakFirstOrder_sobolev_domain (a b : smoothCircle) (ha : ∀ x,a.val x ≠ 0)
    (u v : CircleL2) (h : HasWeakFirstOrder a b u v) :
    ∃ w : Space 1,toCircleL2 1 w=u ∧
      zeroFourierEquiv (derivative 0 1 w)=circleMultiplier (reciprocal a ha) (v-circleMultiplier b u) :=
  (weakCircleDerivative_iff_sobolev 1 u _).mp ((weakFirstOrder_iff_derivative a b ha u v).mp h)

theorem derivative_order_zero (k : ℕ) (u : Space (k+0)) : derivative k 0 u=u := by
  apply coefficient_injective k
  funext n
  rw [derivative_coefficient,pow_zero,one_mul]
  simp only [Nat.add_zero]

theorem sobolevOperator_firstOrder (a b : smoothCircle) (u : Space 1) :
    sobolevOperator 0 1 ![b,a] u=
      multiplier 0 b (lower (Nat.zero_le 1) u)+multiplier 0 a (derivative 0 1 u) := by
  simp only [sobolevOperator,sum_apply,ContinuousLinearMap.comp_apply]
  rw [Fin.sum_univ_two]
  change multiplier 0 b (derivative 0 0 (lower (Nat.zero_le 1) u))+
    multiplier 0 a (derivative 0 1 (lower (le_refl 1) u))=_
  rw [derivative_order_zero,lower_self]

theorem circleMultiplier_fourier (a : smoothCircle) (u : Space 0) :
    circleMultiplier a (zeroFourierEquiv u)=zeroFourierEquiv (multiplier 0 a u) := by
  change zeroFourierEquiv (multiplier 0 a (zeroFourierEquiv.symm (zeroFourierEquiv u)))=_
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem weakFirstOrder_iff_sobolev (a b : smoothCircle) (ha : ∀ x,a.val x ≠ 0)
    (u v : CircleL2) : HasWeakFirstOrder a b u v ↔
    ∃ w : Space 1,toCircleL2 1 w=u ∧ zeroFourierEquiv (sobolevOperator 0 1 ![b,a] w)=v := by
  rw [weakFirstOrder_iff_derivative a b ha,weakCircleDerivative_iff_sobolev]
  constructor
  · rintro ⟨w,hw,hd⟩
    refine ⟨w,hw,?_⟩
    have H := congrArg (circleMultiplier a) hd
    rw [circleMultiplier_reciprocal_right,circleMultiplier_fourier] at H
    rw [sobolevOperator_firstOrder,map_add,H]
    have hb : zeroFourierEquiv (multiplier 0 b (lower (Nat.zero_le 1) w))=circleMultiplier b u := by
      rw [← circleMultiplier_fourier]
      exact congrArg (circleMultiplier b) hw
    rw [hb]
    abel
  · rintro ⟨w,hw,hd⟩
    refine ⟨w,hw,?_⟩
    rw [sobolevOperator_firstOrder,map_add,← circleMultiplier_fourier,← circleMultiplier_fourier] at hd
    change circleMultiplier b (toCircleL2 1 w)+circleMultiplier a (zeroFourierEquiv (derivative 0 1 w))=v at hd
    rw [hw] at hd
    have H : v-circleMultiplier b u=circleMultiplier a (zeroFourierEquiv (derivative 0 1 w)) := by
      rw [← hd]; abel
    rw [H]
    rw [circleMultiplier_fourier,circleMultiplier_fourier,multiplier_reciprocal]

theorem weakFirstOrder_regular (a b : smoothCircle) (ha : ∀ x,a.val x ≠ 0)
    (u : CircleL2) (f : smoothCircle) (h : HasWeakFirstOrder a b u (smoothL2 f)) :
    ∃ g : smoothCircle,smoothL2 g=u ∧ smoothOperator 1 ![b,a] g=f := by
  obtain ⟨w,hw,hd⟩ := (weakFirstOrder_iff_sobolev a b ha u (smoothL2 f)).mp h
  have H : sobolevOperator 0 1 ![b,a] w=smoothFourierLM 0 f := zeroFourierEquiv.injective hd
  obtain ⟨g,hg,hgf⟩ := scalarElliptic_regular 0 0 ![b,a] ha w f H
  refine ⟨g,?_,hgf⟩
  change zeroFourierEquiv (smoothFourierLM 0 g)=u
  rw [← lower_smooth (Nat.zero_le 1) g,hg]
  exact hw

end ANNS.CircleSobolev
