module

public import ANNS.ChapterI.CircleFormalAdjoint
public import ANNS.ChapterI.CircleDivergenceGain

/-! # Weak scalar elliptic equations on actual circle L²

The definition tests against the proved full formal adjoint. Its Fourier
identity is in divergence form, with a proved unchanged leading coefficient.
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

def HasWeakScalarEquation (m : ℕ) (a : Fin (m+1) → smoothCircle) (u v : CircleL2) : Prop :=
  ∀ f : smoothCircle,inner ℂ (smoothL2 (scalarFormalAdjointTest m a f)) u=inner ℂ (smoothL2 f) v

def scalarDivergenceCoefficients (m : ℕ) (a : Fin (m+1) → smoothCircle) (j : Fin (m+1)) : smoothCircle :=
  (-1 : ℂ)^j.val • smoothConjugate (scalarFormalAdjointCoefficients m a j)

theorem scalarDivergenceCoefficients_top (m : ℕ) (a : Fin (m+1) → smoothCircle) :
    scalarDivergenceCoefficients m a (Fin.last m)=a (Fin.last m) := by
  rw [scalarDivergenceCoefficients,scalarFormalAdjointCoefficients_top]
  apply smoothCircle_ext_lift
  intro t
  change (-1 : ℂ)^m*conj ((-1 : ℂ)^m*conj ((a (Fin.last m)).val (t : AddCircle (2*Real.pi)) ))=_
  simp only [map_mul,map_pow,map_neg,map_one,starRingEnd_self_apply]
  rw [← mul_assoc,← mul_pow]
  norm_num

theorem multiplier_smul_coefficient (k : ℕ) (c : ℂ) (a : smoothCircle) (u : Space k) :
    multiplier k (c • a) u=c • multiplier k a u := by
  refine (smoothFourierLM_dense k).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  rw [multiplier_smooth,multiplier_smooth,← map_smul]
  congr 1
  apply smoothCircle_ext_lift
  intro t
  exact mul_assoc _ _ _

theorem multiplier_left_pairing (a : smoothCircle) (u v : Space 0) :
    inner ℂ (multiplier 0 a u) v=inner ℂ u (multiplier 0 (smoothConjugate a) v) := by
  have h := multiplier_pairing (smoothConjugate a) u v
  rwa [smoothConjugate_involutive] at h

theorem conjugate_derivative_power (m : ℕ) (n : ℤ) :
    conj (((n : ℂ)*Complex.I)^m)=(-1 : ℂ)^m*((n : ℂ)*Complex.I)^m := by
  have hs : (-1 : ℂ)^m*(-1 : ℂ)^m=1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1 : ℂ)^m*(-1 : ℂ)^m)*conj (((n : ℂ)*Complex.I)^m) := by rw [hs,one_mul]
    _ = _ := by rw [mul_assoc,conjugate_derivative_factor]

theorem weakScalar_coefficient (m : ℕ) (a : Fin (m+1) → smoothCircle) (u v : CircleL2)
    (h : HasWeakScalarEquation m a u v) (n : ℤ) :
    (∑ j : Fin (m+1),((n : ℂ)*Complex.I)^j.val*
      coefficient 0 (multiplier 0 (scalarDivergenceCoefficients m a j) (zeroFourierEquiv.symm u)) n)=
        coefficient 0 (zeroFourierEquiv.symm v) n := by
  obtain ⟨u,rfl⟩ := zeroFourierEquiv.surjective u
  obtain ⟨v,rfl⟩ := zeroFourierEquiv.surjective v
  simp only [LinearIsometryEquiv.symm_apply_apply]
  have H := h (smoothFourierMonomial n)
  change inner ℂ (zeroFourierEquiv (smoothFourierLM 0 (scalarFormalAdjointTest m a (smoothFourierMonomial n))))
    (zeroFourierEquiv u)=inner ℂ (zeroFourierEquiv (smoothFourierLM 0 (smoothFourierMonomial n))) (zeroFourierEquiv v) at H
  rw [zeroFourierEquiv.inner_map_map,zeroFourierEquiv.inner_map_map,scalarFormalAdjointTest_formula,
    monomial_inner_zero] at H
  simp only [smoothOperator,LinearMap.sum_apply,LinearMap.comp_apply] at H
  change inner ℂ (smoothFourierLM 0 (∑ j : Fin (m+1),smoothMultiplyLM (scalarFormalAdjointCoefficients m a j)
    (smoothDerivative j.val (smoothFourierMonomial n)))) u=_ at H
  simp only [monomial_derivative,map_smul,map_sum,sum_inner,inner_smul_left,
    ← multiplier_smooth,multiplier_left_pairing,monomial_inner_zero,conjugate_derivative_power] at H
  rw [← H]
  apply Finset.sum_congr rfl
  intro j _
  rw [scalarDivergenceCoefficients,multiplier_smul_coefficient,coefficient_smul]
  ring

theorem weakScalar_sobolev_domain (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0) (u v : CircleL2)
    (h : HasWeakScalarEquation m a u v) :
    ∃ w : Space m,toCircleL2 m w=u := by
  obtain ⟨w,hw⟩ := divergence_sobolev_domain m (scalarDivergenceCoefficients m a)
    (by simpa only [scalarDivergenceCoefficients_top] using ha)
    (zeroFourierEquiv.symm u) (zeroFourierEquiv.symm v) (weakScalar_coefficient m a u v h)
  refine ⟨w,?_⟩
  change zeroFourierEquiv (lower (Nat.zero_le m) w)=u
  rw [hw,LinearIsometryEquiv.apply_symm_apply]

end ANNS.CircleSobolev
