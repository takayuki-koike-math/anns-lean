module

public import ANNS.ChapterI.CircleSmoothLeibniz

/-! # Formal adjoints of all scalar circle differential operators

The full finite coefficient formula, leading coefficient, and integrated
pairing are proved on actual smooth circle functions, at every order.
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

def scalarFormalAdjointTest (m : ℕ) (a : Fin (m+1) → smoothCircle) : smoothCircle →ₗ[ℂ] smoothCircle :=
  ∑ j : Fin (m+1),(-1 : ℂ)^j.val •
    ((smoothDerivativeLM j.val).comp (smoothMultiplyLM (smoothConjugate (a j))))

def scalarFormalAdjointCoefficients (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (i : Fin (m+1)) : smoothCircle :=
  ∑ j : Fin (m+1),((-1 : ℂ)^j.val*(j.val.choose i.val : ℂ)) •
    smoothDerivative (j.val-i.val) (smoothConjugate (a j))

theorem scalarFormalAdjointTest_formula (m : ℕ) (a : Fin (m+1) → smoothCircle) (f : smoothCircle) :
    scalarFormalAdjointTest m a f=smoothOperator m (scalarFormalAdjointCoefficients m a) f := by
  calc
    _ = ∑ j : Fin (m+1),(-1 : ℂ)^j.val •
        (∑ i : Fin (m+1),(j.val.choose i.val : ℂ) •
          smoothMultiplyLM (smoothDerivative (j.val-i.val) (smoothConjugate (a j))) (smoothDerivative i.val f)) := by
      simp only [scalarFormalAdjointTest,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [show smoothDerivativeLM j.val (smoothMultiplyLM (smoothConjugate (a j)) f)=
        smoothDerivative j.val (smoothMultiplyLM (smoothConjugate (a j)) f) from rfl,
        smoothDerivative_mul_expansion_le j.val m (Nat.le_of_lt_succ j.isLt)]
    _ = _ := by
      apply smoothCircle_ext_lift
      intro t
      simp only [smoothOperator,LinearMap.sum_apply,LinearMap.comp_apply,
        Submodule.coe_sum,ContinuousMap.sum_apply,Submodule.coe_smul,ContinuousMap.smul_apply]
      change (∑ j : Fin (m+1),(-1 : ℂ)^j.val*(∑ i : Fin (m+1),(j.val.choose i.val : ℂ)*
        ((smoothDerivative (j.val-i.val) (smoothConjugate (a j))).val (t : AddCircle (2*Real.pi))*
          (smoothDerivative i.val f).val (t : AddCircle (2*Real.pi)))))=
        ∑ i : Fin (m+1),(scalarFormalAdjointCoefficients m a i).val (t : AddCircle (2*Real.pi))*
          (smoothDerivative i.val f).val (t : AddCircle (2*Real.pi))
      simp only [scalarFormalAdjointCoefficients,Submodule.coe_sum,ContinuousMap.sum_apply,
        Submodule.coe_smul,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem scalarFormalAdjointCoefficients_top (m : ℕ) (a : Fin (m+1) → smoothCircle) :
    scalarFormalAdjointCoefficients m a (Fin.last m)=(-1 : ℂ)^m • smoothConjugate (a (Fin.last m)) := by
  unfold scalarFormalAdjointCoefficients
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp only [Fin.val_last,Nat.sub_self,Nat.choose_self,Nat.cast_one,mul_one,smoothDerivative_order_zero]
  · intro j _ hj
    have hjm : j.val < m := by
      have hle : j.val ≤ m := Nat.le_of_lt_succ j.isLt
      have hne : j.val ≠ m := by
        intro h
        exact hj (Fin.ext h)
      omega
    simp only [Fin.val_last,Nat.choose_eq_zero_of_lt hjm,Nat.cast_zero,mul_zero,zero_smul]
  · simp

theorem scalarFormalAdjointCoefficients_elliptic (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0) :
    ∀ x,(scalarFormalAdjointCoefficients m a (Fin.last m)).val x ≠ 0 := by
  intro x
  rw [scalarFormalAdjointCoefficients_top]
  change (-1 : ℂ)^m*conj ((a (Fin.last m)).val x) ≠ 0
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((map_ne_zero (starRingEnd ℂ)).mpr (ha x))

theorem scalarFormalAdjoint_pairing (m : ℕ) (a : Fin (m+1) → smoothCircle) (f g : smoothCircle) :
    inner ℂ (smoothL2 (scalarFormalAdjointTest m a f)) (smoothL2 g)=
      inner ℂ (smoothL2 f) (smoothL2 (smoothOperator m a g)) := by
  simp only [scalarFormalAdjointTest,smoothOperator,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,
    map_pow,map_neg,map_one]
  apply Finset.sum_congr rfl
  intro j _
  have H := smoothDerivative_pairing j.val (smoothMultiplyLM (smoothConjugate (a j)) f) g
  rw [smoothL2_multiply,circleMultiplier_pairing,← smoothL2_multiply] at H
  exact H.symm

theorem scalarFormalAdjointTest_double (m : ℕ) (a : Fin (m+1) → smoothCircle) (f : smoothCircle) :
    scalarFormalAdjointTest m (scalarFormalAdjointCoefficients m a) f=smoothOperator m a f := by
  let u := scalarFormalAdjointTest m (scalarFormalAdjointCoefficients m a) f
  let v := smoothOperator m a f
  have hp (g : smoothCircle) : inner ℂ (smoothL2 u) (smoothL2 g)=inner ℂ (smoothL2 v) (smoothL2 g) := by
    have H := scalarFormalAdjoint_pairing m (scalarFormalAdjointCoefficients m a) f g
    rw [← scalarFormalAdjointTest_formula] at H
    have K := congrArg conj (scalarFormalAdjoint_pairing m a g f)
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

end ANNS.CircleSobolev
