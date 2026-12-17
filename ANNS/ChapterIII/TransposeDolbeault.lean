module

public import ANNS.ChapterIII.CurrentPullType

/-! # ANNS III.1, (125). The sign for transpose differentiation of a homogeneous current -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open MeasureTheory Positivity

open Transport

theorem sign_monomial (t : Side) (i : Fin n) (J : Index p n) (K : Index q n) :
    basisGen t i * monomial J K = ((-1:ℂ)^(p+q)) • (monomial J K * basisGen t i) := by
  rw [monomial,basisGen,← mul_assoc,gen_word_comm,smul_mul_assoc,mul_assoc,
    gen_word_comm t .anti,mul_smul_comm,smul_smul,pow_add,mul_assoc]

theorem action_derivative_monomial (t : Side) (T : Current U) (J : Index p n) (K : Index q n)
    (φ : Test U) (w : Alg n) :
    action U (onCurrents U t (T ⊗ₜ[ℂ] monomial J K)) (φ ⊗ₜ[ℂ] w) =
      (-1:ℂ)^(p+q+1) * action U (T ⊗ₜ[ℂ] monomial J K) (onTests U t (φ ⊗ₜ[ℂ] w)) := by
  simp only [onCurrents,onTests,derivative,derive_simple,map_sum,LinearMap.sum_apply,
    action_basic,transposed,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sign_monomial,smul_mul_assoc,mul_assoc (monomial J K),map_smul,smul_eq_mul,pow_succ]
  ring

theorem action_derivative (t : Side) {S : Field (Current U) n}
    (hs : S ∈ forms (Current U) n p q) (η : Field (Test U) n) :
    action U (onCurrents U t S) η = (-1:ℂ)^(p+q+1) * action U S (onTests U t η) := by
  refine form_induction (fun A ↦ action U (onCurrents U t A) η =
    (-1:ℂ)^(p+q+1) * action U A (onTests U t η)) ?_ ?_ ?_ ?_ hs
  · intro T J K
    induction η using TensorProduct.inductionOn with
    | tmul φ a => exact action_derivative_monomial t T J K φ a
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,mul_add]
  · simp
  · intro a b ha hb
    rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,ha,hb,mul_add]
  · intro c a ha
    rw [map_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,ha,
      smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem formula_125_homogeneous (h : Biholomorphic F G U V) (t : Side) {S : Field (Current V) n}
    (hs : S ∈ forms (Current V) n p q) :
    pullCurrent h (onCurrents V t S) = onCurrents U t (pullCurrent h S) := by
  apply action_ext
  intro φ a
  rw [pullCurrent_action,action_derivative t hs,action_derivative t (pullCurrent_mem h hs),
    pullCurrent_action,formula_125_tests]

end ANNS.ChapterIII.Bidegree
