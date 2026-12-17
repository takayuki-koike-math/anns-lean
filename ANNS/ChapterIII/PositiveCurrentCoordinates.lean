module

public import ANNS.ChapterIII.PositiveTestForms

/-! # ANNS III.1.5 and p.373. Coordinate matrices and the intrinsic test for currents -/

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

open Matrix Positivity

open Transport

variable {A : H n → Matrix (Fin q) (Fin n) ℂ}

open scoped Matrix

variable {κ : Type} [Fintype κ]

theorem determinant_weight (b : Fin p ⊕ Fin q ≃ Fin n) (R S : Matrix (Fin p) (Fin n) ℂ)
    (A : Matrix (Fin q) (Fin n) ℂ) :
    (rows b R A).det * conj (rows b S A).det = (R.fromRows A * (S.fromRows A)ᴴ).det := by
  rw [← star_def,← Matrix.det_conjTranspose,← Matrix.det_mul,rows,rows,
    conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    det_submatrix_equiv_self]

theorem density_weight (b : Fin p ⊕ Fin q ≃ Fin n) (R S : Matrix (Fin p) (Fin n) ℂ)
    (A : Matrix (Fin q) (Fin n) ℂ) :
    density n (pair R.row S.row * test A) = (rows b R A).det * conj (rows b S A).det := by
  have e : p + q = n := by simpa using Fintype.card_congr b
  subst n
  rw [test,pair_append,rows_append,rows_append,pair_det,map_smul,density_volume,smul_eq_mul,mul_one,
    determinant_weight,determinant_weight]

def matrixCurrent (R : κ → Matrix (Fin p) (Fin n) ℂ) (T : Matrix κ κ (Current U)) :
    Field (Current U) n := ∑ j, ∑ k, T j k ⊗ₜ[ℂ] pair (R j).row (R k).row

theorem matrixCurrent_type (R : κ → Matrix (Fin p) (Fin n) ℂ) (T : Matrix κ κ (Current U)) :
    matrixCurrent R T ∈ forms (Current U) n p p := by
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦ ?_
  rw [pair,tmul_smul]
  exact Submodule.smul_mem _ _ (pure_mem _ _ _)

theorem topTest_rows (b : Fin p ⊕ Fin q ≃ Fin n) (R S : Matrix (Fin p) (Fin n) ℂ)
    (hA : SmoothRows U A) (φ : Test U) :
    topTest (pair R.row S.row) (rowTest hA φ) = weighted _ (smooth_weight b hA R S) φ := by
  apply test_ext
  intro y hy
  rw [topTest_apply _ _ hy,rowTest_apply _ _ hy,mul_smul_comm,map_smul,
    density_weight b,smul_eq_mul,weighted_apply,weight,mul_comm]

theorem action_rows (b : Fin p ⊕ Fin q ≃ Fin n) (R : κ → Matrix (Fin p) (Fin n) ℂ)
    (T : Matrix κ κ (Current U)) (hA : SmoothRows U A) (φ : Test U) :
    action U (matrixCurrent R T) (rowTest hA φ) = currentWedge b R T hA φ := by
  simp only [matrixCurrent,map_sum,LinearMap.sum_apply,action_pure,topTest_rows b,currentWedge]

/-- On real homogeneous currents this is the wedge test in Definition III.1.5. -/
def NonnegativeTests (q : ℕ) (S : Field (Current U) n) : Prop :=
  ∀ (A : H n → Matrix (Fin q) (Fin n) ℂ) (hA : SmoothRows U A),
    IsPositiveMeasure U (fun φ ↦ action U S (rowTest hA φ))

theorem nonnegative_iff (b : Fin p ⊕ Fin q ≃ Fin n) (R : κ → Matrix (Fin p) (Fin n) ℂ)
    (T : Matrix κ κ (Current U)) :
    NonnegativeTests q (matrixCurrent R T) ↔ SemipositiveCurrent b R T := by
  simp only [NonnegativeTests,SemipositiveCurrent,action_rows b]

end ANNS.ChapterIII.Bidegree
