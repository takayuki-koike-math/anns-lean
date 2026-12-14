module

public import ANNS.ChapterI.CircleFirstOrderWeak
public import ANNS.ChapterI.CircleScalarRealization

/-! # Full adjoint domains for variable-coefficient first-order circle operators

The coefficient formula for the formal adjoint is proved by Leibniz and
integration by parts. Weak regularity then identifies the actual von Neumann
adjoint, including its full Sobolev domain, rather than only its smooth action.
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

theorem smoothOperator_firstOrder (a b f : smoothCircle) :
    smoothOperator 1 ![b,a] f=smoothMultiplyLM b f+smoothMultiplyLM a (smoothDerivative 1 f) := by
  apply smoothFourierLM_injective 0
  rw [← sobolevOperator_smooth,sobolevOperator_firstOrder,lower_smooth,derivative_smooth,
    multiplier_smooth,multiplier_smooth,map_add]

theorem smoothDerivative_one_multiply (a f : smoothCircle) :
    smoothDerivative 1 (smoothMultiplyLM a f)=
      smoothMultiplyLM (smoothDerivative 1 a) f+smoothMultiplyLM a (smoothDerivative 1 f) := by
  apply smoothCircle_ext_lift
  intro t
  change (smoothDerivative 1 (smoothMultiplyLM a f)).val (t : AddCircle (2*Real.pi))=
    (smoothDerivative 1 a).val (t : AddCircle (2*Real.pi))*f.val (t : AddCircle (2*Real.pi))+
      a.val (t : AddCircle (2*Real.pi))*(smoothDerivative 1 f).val (t : AddCircle (2*Real.pi))
  simp only [smoothDerivative_coe,iteratedDeriv_one]
  exact deriv_mul ((smoothCircle_contDiff a).differentiable (by simp) t)
    ((smoothCircle_contDiff f).differentiable (by simp) t)

def firstOrderAdjointLeading (a : smoothCircle) : smoothCircle := -smoothConjugate a

def firstOrderAdjointZero (a b : smoothCircle) : smoothCircle :=
  smoothConjugate b-smoothDerivative 1 (smoothConjugate a)

theorem firstOrderAdjointTest_formula (a b f : smoothCircle) :
    firstOrderAdjointTest a b f=
      smoothOperator 1 ![firstOrderAdjointZero a b,firstOrderAdjointLeading a] f := by
  rw [smoothOperator_firstOrder]
  change -smoothDerivative 1 (smoothMultiplyLM (smoothConjugate a) f)+
      smoothMultiplyLM (smoothConjugate b) f=_
  rw [smoothDerivative_one_multiply]
  apply smoothCircle_ext_lift
  intro t
  change -((smoothDerivative 1 (smoothConjugate a)).val (t : AddCircle (2*Real.pi))*f.val (t : AddCircle (2*Real.pi))+
      (smoothConjugate a).val (t : AddCircle (2*Real.pi))*(smoothDerivative 1 f).val (t : AddCircle (2*Real.pi)))+
      (smoothConjugate b).val (t : AddCircle (2*Real.pi))*f.val (t : AddCircle (2*Real.pi))=
    ((smoothConjugate b).val (t : AddCircle (2*Real.pi))-(smoothDerivative 1 (smoothConjugate a)).val (t : AddCircle (2*Real.pi)))*
      f.val (t : AddCircle (2*Real.pi))+(-((smoothConjugate a).val (t : AddCircle (2*Real.pi))))*
      (smoothDerivative 1 f).val (t : AddCircle (2*Real.pi))
  ring

theorem smoothDerivative_pairing (m : ℕ) (f g : smoothCircle) :
    inner ℂ (smoothL2 f) (smoothL2 (smoothDerivative m g))=
      (-1 : ℂ)^m*inner ℂ (smoothL2 (smoothDerivative m f)) (smoothL2 g) := by
  have h := sobolev_weakCircleDerivative m (smoothFourierLM (0+m) g) f
  rw [toCircleL2_smoothL2,derivative_smooth,← smoothL2_eq_toLp,← smoothL2_eq_toLp] at h
  exact h

theorem firstOrder_formal_pairing (a b f g : smoothCircle) :
    inner ℂ (smoothL2 (firstOrderAdjointTest a b f)) (smoothL2 g)=
      inner ℂ (smoothL2 f) (smoothL2 (smoothOperator 1 ![b,a] g)) := by
  rw [firstOrderAdjointTest_pairing,smoothOperator_firstOrder,map_add,
    smoothL2_multiply,smoothL2_multiply,inner_add_right]
  have H := smoothDerivative_pairing 1 (smoothMultiplyLM (smoothConjugate a) f) g
  rw [smoothL2_multiply,circleMultiplier_pairing] at H
  simp only [pow_one,neg_one_mul] at H
  linear_combination -H

theorem firstOrderAdjointTest_double (a b f : smoothCircle) :
    firstOrderAdjointTest (firstOrderAdjointLeading a) (firstOrderAdjointZero a b) f=
      smoothOperator 1 ![b,a] f := by
  let u := firstOrderAdjointTest (firstOrderAdjointLeading a) (firstOrderAdjointZero a b) f
  let v := smoothOperator 1 ![b,a] f
  have hp (g : smoothCircle) : inner ℂ (smoothL2 u) (smoothL2 g)=inner ℂ (smoothL2 v) (smoothL2 g) := by
    have H := firstOrder_formal_pairing (firstOrderAdjointLeading a) (firstOrderAdjointZero a b) f g
    rw [← firstOrderAdjointTest_formula] at H
    have K := congrArg conj (firstOrder_formal_pairing a b g f)
    simp only [inner_conj_symm] at K
    exact H.trans K
  have hz : inner ℂ (smoothL2 (u-v)) (smoothL2 (u-v))=0 := by
    have H := hp (u-v)
    rw [map_sub] at H
    rw [map_sub,inner_sub_left,H,sub_self]
  have hs : smoothL2 (u-v)=0 := inner_self_eq_zero.mp hz
  have hs' : smoothL2 u-smoothL2 v=0 := by rwa [map_sub] at hs
  change zeroFourierEquiv (smoothFourierLM 0 u)-zeroFourierEquiv (smoothFourierLM 0 v)=0 at hs'
  apply smoothFourierLM_injective 0
  apply zeroFourierEquiv.injective
  exact sub_eq_zero.mp hs'

theorem firstOrderAdjointLeading_ne (a : smoothCircle) (ha : ∀ x,a.val x ≠ 0) :
    ∀ x,(firstOrderAdjointLeading a).val x ≠ 0 := by
  intro x
  change -conj (a.val x) ≠ 0
  exact neg_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr (ha x))

theorem circleFirstOrder_adjoint (a b : smoothCircle) (ha : ∀ x,a.val x ≠ 0) :
    (circleScalarOperator 1 ![b,a]).adjoint=
      circleScalarOperator 1 ![firstOrderAdjointZero a b,firstOrderAdjointLeading a] := by
  apply LinearPMap.eq_of_eq_graph
  ext p
  rw [circleScalarOperator_adjoint_graph,circleScalarOperator_graph,
    ← weakFirstOrder_iff_sobolev _ _ (firstOrderAdjointLeading_ne a ha)]
  simp only [HasWeakFirstOrder,firstOrderAdjointTest_double]

theorem circleFirstOrder_adjoint_domain (a b : smoothCircle) (ha : ∀ x,a.val x ≠ 0) :
    (circleScalarOperator 1 ![b,a]).adjoint.domain=(circleScalarOperator 1 ![b,a]).domain := by
  rw [circleFirstOrder_adjoint a b ha]
  ext u
  simp only [circleScalarOperator_domain]

end ANNS.CircleSobolev
