module

public import ANNS.ChapterIII.FormMatrices

/-! # ANNS III.2.19. Entrywise Dolbeault and exterior differentiation of products. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

variable {L M : Table U r s}

theorem op_add (t : Side) (L M : Table U r s) :
    opMatrix t (L+M) = opMatrix t L + opMatrix t M :=
  Matrix.ext fun i j ↦ map_add (onForms U t) (L i j) (M i j)

theorem diff_add (L M : Table U r s) : diff (L+M) = diff L + diff M :=
  Matrix.ext fun i j ↦ map_add (d (direction U)) (L i j) (M i j)

theorem op_square (t : Side) (L : Table U r s) : opMatrix t (opMatrix t L) = 0 :=
  Matrix.ext fun i j ↦ (mini_exercise_1_10 U t).1 (L i j)

theorem diff_square (L : Table U r s) : diff (diff L) = 0 :=
  Matrix.ext fun i j ↦ exterior_square (L i j)

theorem Typed.op_mul (t : Side) (h : Typed 0 0 L) (K : Table U s k) :
    opMatrix t (L*K) = opMatrix t L * K + L * opMatrix t K := by
  ext i j
  simp only [opMatrix,Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [partial_wedge t (h i a),Nat.zero_add,pow_zero,one_smul]

theorem Typed.diff_mul (h : Typed 0 0 L) (K : Table U s k) :
    diff (L*K) = diff L * K + L * diff K := by
  rw [diff_eq,diff_eq,diff_eq,h.op_mul,h.op_mul,Matrix.add_mul,Matrix.mul_add]
  abel

theorem IsOne.op_mul (t : Side) (h : IsOne L) (K : Table U s k) :
    opMatrix t (L*K) = opMatrix t L * K - L * opMatrix t K := by
  ext i j
  simp only [opMatrix,Matrix.map_apply,Matrix.mul_apply,Matrix.sub_apply,map_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ one_leibniz t (h i a) _

theorem IsOne.diff_mul (h : IsOne L) (K : Table U s k) :
    diff (L*K) = diff L * K - L * diff K := by
  rw [diff_eq,diff_eq,diff_eq,h.op_mul,h.op_mul,Matrix.add_mul,Matrix.mul_add]
  abel

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
