module

public import ANNS.ChapterIII.CoordinateMinor
public import ANNS.ChapterIII.FundamentalForm

/-! # ANNS III.1.7(iii). Testing by complex lines -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.OneOne

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

open Positivity

def singleRow (i : Fin n) : Matrix (Fin 1) (Fin n) ℂ :=
  (1 : Mat n).submatrix (fun _ ↦ i) id

theorem singleRow_det (M : Matrix (Fin n) (Fin 1) ℂ) (i : Fin n) :
    (singleRow i * M).det = M i 0 := by
  rw [singleRow,← submatrix_id_id M,← submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.one_mul,det_fin_one]
  rfl

theorem value_eq_h (A : Mat n) (u : H n) : value A u = h A u u := by
  simp only [h_matrix,value,mulVec,dotProduct,Finset.mul_sum,Pi.star_apply,star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem pull_line (A : Mat n) (M : Matrix (Fin n) (Fin 1) ℂ) :
    pullCoeff singleRow A M = h A (M.col 0) (M.col 0) := by
  simp only [pullCoeff,singleRow_det,← value_eq_h]
  rfl

theorem lines_iff_posSemidef (hA : A.IsHermitian) :
    (∀ u, 0 ≤ h A u u) ↔ A.PosSemidef := by
  refine ⟨fun hp ↦ ?_,h_semidef⟩
  have ht := PosSemidef.of_dotProduct_mulVec_nonneg hA.transpose hp
  exact transpose_transpose A ▸ ht.transpose

theorem lemma_1_7_iii (hn : 1 ≤ n) (hA : A.IsHermitian) :
    WeaklyPositive (Positivity.split hn) singleRow A ↔ A.PosSemidef := by
  rw [lemma_1_7,← lines_iff_posSemidef hA]
  simp only [pull_line]
  exact ⟨fun h u ↦ h (Matrix.of fun i _ ↦ u i),fun h M ↦ h (M.col 0)⟩

end ANNS.ChapterIII.OneOne
