module

public import ANNS.ChapterIII.PositiveVolume

/-! # ANNS III.1.5–7. Recovering the coefficient of the actual top exterior product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

variable {n p q : ℕ}

variable {κ : Type} [Fintype κ]

/-- Formula (94). Equal rows in different decompositions are permitted. -/
def ppForm (R : κ → Matrix (Fin p) (Fin n) ℂ) (a : Matrix κ κ ℂ) : Alg n :=
  ∑ j, ∑ k, a j k • pair (R j).row (R k).row

def test (A : Matrix (Fin q) (Fin n) ℂ) : Alg n := pair A.row A.row

theorem test_product (A : Matrix (Fin q) (Fin n) ℂ) :
    test A = (List.ofFn fun j ↦ I • (gen .hol (A.row j) * gen .anti (conj (A.row j)))).prod :=
  pair_rows _

theorem rows_append (R : Matrix (Fin p) (Fin (p+q)) ℂ) (A : Matrix (Fin q) (Fin (p+q)) ℂ) :
    Fin.append R.row A.row = (rows finSumFinEquiv R A).row := by
  funext i j
  refine Fin.addCases ?_ ?_ i <;> intro k <;>
    simp only [rows,Matrix.row,submatrix_apply,id_eq,Fin.append_left,Fin.append_right,
      finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,fromRows_apply_inl,
      fromRows_apply_inr]

theorem ppForm_top (R : κ → Matrix (Fin n) (Fin n) ℂ) (a : Matrix κ κ ℂ) :
    ppForm R a = value a (fun j ↦ (R j).det) • volume n := by
  simp only [ppForm,value,pair_det,Finset.sum_smul,smul_smul,mul_assoc]

theorem test_coefficient (R : κ → Matrix (Fin p) (Fin (p+q)) ℂ) (a : Matrix κ κ ℂ)
    (A : Matrix (Fin q) (Fin (p+q)) ℂ) :
    ppForm R a * test A = wedgeCoeff finSumFinEquiv R a A • volume (p+q) := by
  simp only [ppForm,test,Finset.sum_mul,smul_mul_assoc,pair_append,rows_append,
    pair_det,wedgeCoeff,value,Finset.sum_smul,smul_smul,mul_assoc]

def SemipositiveAt (q : ℕ) (ω : Alg n) : Prop :=
  ∀ A : Matrix (Fin q) (Fin n) ℂ, ∃ c : ℝ, 0 ≤ c ∧ ω * test A = (c:ℂ) • volume n

theorem semipositive_iff (R : κ → Matrix (Fin p) (Fin (p+q)) ℂ) (a : Matrix κ κ ℂ) :
    SemipositiveAt q (ppForm R a) ↔ WeaklyPositive finSumFinEquiv R a := by
  simp only [SemipositiveAt,WeaklyPositive,test_coefficient,nonneg_iff_coeff,
    (volume_injective _).eq_iff]

end ANNS.ChapterIII.Bidegree
