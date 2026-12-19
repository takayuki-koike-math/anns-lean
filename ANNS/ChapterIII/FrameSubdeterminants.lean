module

public import ANNS.ChapterIII.FrameStrong

/-! # ANNS III.2.100. Coordinate wedges and the Cauchy–Binet formula via the existing alternating basis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

theorem dual_selector (J K : Index p n) :
    (selector J * (selector K)ᵀ).det = if J = K then 1 else 0 := by
  rw [selector_mul]
  split_ifs with he
  · subst K
    have h : (selector J)ᵀ.submatrix J id = (1 : Matrix (Fin p) (Fin p) ℂ) := by
      ext i j
      simp [selector,Matrix.one_apply]
    rw [h,det_one]
  by_cases h : Set.range J ⊆ Set.range K
  · have h' : ¬ Set.range K ⊆ Set.range J := fun hk ↦
      he (OrderEmbedding.eq_of_range_eq (Set.Subset.antisymm h hk))
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := Set.not_subset.mp h'
    apply det_eq_zero_of_column_eq_zero j
    intro i
    simp [selector,show J i ≠ K j from fun e ↦ hj ⟨i,e⟩]
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.not_subset.mp h
  apply det_eq_zero_of_row_eq_zero i
  intro j
  simp [selector,show J i ≠ K j from fun e ↦ hi ⟨j,e.symm⟩]

theorem eval_rows (A : Matrix (Fin p) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    evaluate B.col (word .hol A.row) = (A * B).det := by
  rw [word,evaluate_det,← det_transpose (A * B)]
  congr 1
  ext i j
  simp only [of_apply,Function.comp_apply,hol,transpose_apply]
  rfl

theorem cauchy_binet (A : Matrix (Fin p) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    (A * B).det = ∑ J : Index p n, (A * (selector J)ᵀ).det * (selector J * B).det := by
  simp_rw [← eval_rows]
  refine word_induction .hol A.row (fun w ↦ evaluate B.col w =
    ∑ J : Index p n,evaluate (selector J)ᵀ.col w * evaluate B.col (word .hol (selector J).row))
    ?_ ?_ ?_ ?_
  · intro K
    simp only [eval_rows,dual_selector]
    simp [ite_mul]
  · simp
  · intro u v hu hv
    rw [map_add,hu,hv,← Finset.sum_add_distrib]
    simp only [map_add,add_mul]
  · intro c u hu
    simp only [map_smul,hu,smul_eq_mul,Finset.mul_sum,mul_assoc]

end ANNS.ChapterIII.Bidegree.Frame
