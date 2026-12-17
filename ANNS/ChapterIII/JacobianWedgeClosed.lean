module

public import ANNS.ChapterIII.DifferentialWedge

/-! # ANNS III.1, (125). Cancellation of the Hessian terms -/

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

namespace Substitution

theorem second_cancel (h : Substitution F U V) (s t : Side) (i : Fin m)
    (a : Scalar U) (v : Alg n) :
    (∑ j, ∑ k, byScalar (partialOp (direction U) s k (h.entry t i j)) a ⊗ₜ[ℂ]
      (basisGen s k * (basisGen t j * v))) = 0 := by
  by_cases he : s = t
  · subst t
    generalize hsum : (∑ j, ∑ k, byScalar (partialOp (direction U) s k (h.entry s i j)) a ⊗ₜ[ℂ]
      (basisGen s k * (basisGen s j * v))) = b
    suffices hh : b+b = 0 by
      rw [← two_smul ℂ b,smul_eq_zero] at hh
      exact hh.resolve_left (by norm_num)
    rw [← hsum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    rw [h.entry_closed s s i j k,ite_eq_left rfl,← tmul_add,← mul_assoc,← mul_assoc,← add_mul]
    simp [basisGen,gen_swap]
  · apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    rw [h.entry_closed t s i j k,ite_eq_right he]
    have hz : byScalar (0:Scalar U) a = 0 := Subtype.ext (zero_mul _)
    rw [hz,zero_tmul]

theorem d_wedgeRow (h : Substitution F U V) (s t : Side) (i : Fin m)
    (w : Field (Scalar U) n) :
    onForms U s (h.wedgeRow t i w) + h.wedgeRow t i (onForms U s w) = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [onForms,derivative,wedgeRow_pure,derive_simple,map_sum,partial_byScalar,add_tmul,
      Finset.sum_add_distrib]
    rw [h.second_cancel s t i a v,zero_add]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← tmul_add,← mul_assoc,← mul_assoc,← add_mul]
    simp [basisGen,gen_swap]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,add_add_add_comm,ha,hb,zero_add]

end Substitution
end ANNS.ChapterIII.Bidegree
