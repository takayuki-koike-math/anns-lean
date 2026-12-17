module

public import ANNS.ChapterIII.SmoothExteriorPull

/-! # ANNS III.1, (125). Multiplication by a pulled back generator -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

variable {M : Type} [AddCommGroup M] [Module ℂ M]

def prepend (s : Side) (i : Fin n) : Module.End ℂ (Field M n) :=
  TensorProduct.map LinearMap.id (LinearMap.mulLeft ℂ (basisGen s i))

theorem prepend_pure (s : Side) (i : Fin n) (a : M) (v : Alg n) :
    prepend s i (a ⊗ₜ[ℂ] v) = a ⊗ₜ[ℂ] (basisGen s i * v) := rfl

theorem derive_prepend (D : Fin n → Module.End ℂ M) (s t : Side) (i : Fin n) (v : Field M n) :
    derive s D (prepend t i v) = -prepend t i (derive s D v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a u =>
    rw [prepend_pure,derive_simple,derive_simple,map_sum,eq_neg_iff_add_eq_zero,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [prepend_pure,← tmul_add,← mul_assoc,← mul_assoc,← add_mul]
    simp [basisGen,gen_swap]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb,neg_add]

theorem evaluate_prepend (s : Side) (i : Fin n) (v : Field (Scalar U) n) :
    evaluate U x (prepend s i v) = basisGen s i * evaluate U x v := by
  induction v using TensorProduct.inductionOn with
  | tmul f a => rw [prepend_pure,evaluate_basic,evaluate_basic,mul_smul_comm]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,mul_add]

namespace Substitution

def wedgeRow (h : Substitution F U V) (s : Side) (i : Fin m) :
    Module.End ℂ (Field (Scalar U) n) :=
  ∑ j, TensorProduct.map (byScalar (h.entry s i j)) (LinearMap.mulLeft ℂ (basisGen s j))

theorem wedgeRow_pure (h : Substitution F U V) (s : Side) (i : Fin m) (a : Scalar U) (v : Alg n) :
    h.wedgeRow s i (a ⊗ₜ[ℂ] v) =
      ∑ j, byScalar (h.entry s i j) a ⊗ₜ[ℂ] (basisGen s j * v) := by
  simp [wedgeRow,LinearMap.sum_apply]

theorem wedgeRow_apply (h : Substitution F U V) (s : Side) (i : Fin m)
    (v : Field (Scalar U) n) (hx : x ∈ U) :
    evaluate U x (h.wedgeRow s i v) = back (hol F x) (basisGen s i) * evaluate U x v := by
  induction v using TensorProduct.inductionOn with
  | tmul a w =>
    rw [wedgeRow_pure,back_basis,map_sum,Finset.sum_mul,evaluate_basic]
    apply Finset.sum_congr rfl
    intro j _
    rw [evaluate_basic,byScalar_apply,h.entry_apply hx,smul_mul_assoc,mul_smul_comm,smul_smul]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,mul_add]

theorem pullForm_prepend (h : Substitution F U V) (s : Side) (i : Fin m) (v : Field (Scalar V) m) :
    h.pullForm (prepend s i v) = h.wedgeRow s i (h.pullForm v) := by
  apply evaluate_ext
  intro y hy
  rw [h.pullForm_apply _ hy,evaluate_prepend,map_mul,h.wedgeRow_apply _ _ _ hy,h.pullForm_apply _ hy]

end Substitution
end ANNS.ChapterIII.Bidegree
