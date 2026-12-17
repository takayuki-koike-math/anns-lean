module

public import ANNS.ChapterIII.FundamentalForm
public import Mathlib.Analysis.Matrix.PosDef

/-! # ANNS III.1.8. Affine unitary diagonalization with the transposed congruence -/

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

/-- Coefficient of the pullback, with the row convention of formula (95). -/
def pull (A : Mat n) {m : ℕ} (U : Matrix (Fin n) (Fin m) ℂ) : Mat m :=
  (Uᴴ * Aᵀ * U)ᵀ

theorem pull_eq (A : Mat n) {m : ℕ} (U : Matrix (Fin n) (Fin m) ℂ) :
    pull A U = Uᵀ * A * U.map star := by
  rw [pull,transpose_mul,transpose_mul,transpose_transpose,conjTranspose_transpose,Matrix.mul_assoc]

theorem h_pull (A : Mat n) {m : ℕ} (U : Matrix (Fin n) (Fin m) ℂ)
    (u v : H m) : h (pull A U) u v = h A (U *ᵥ u) (U *ᵥ v) := by
  simp only [h,HermitianSignature.matrixForm,pull,transpose_transpose,star_mulVec,
    mulVec_mulVec,dotProduct_mulVec,vecMul_vecMul,Matrix.mul_assoc]

theorem pull_mul (A : Mat n) (U V : Mat n) :
    pull A (U * V) = pull (pull A U) V := by
  simp only [pull,conjTranspose_mul,transpose_transpose,Matrix.mul_assoc]

theorem lemma_1_8 (hA : A.IsHermitian) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (γ : Fin n → ℝ),
      pull A U.val = diagonal (fun j ↦ (γ j : ℂ)) ∧
      (A.PosDef → ∀ j, 0 < γ j) ∧ (A.PosSemidef → ∀ j, 0 ≤ γ j) := by
  refine ⟨hA.transpose.eigenvectorUnitary,hA.transpose.eigenvalues,?_,
    fun hp ↦ hA.transpose.posDef_iff_eigenvalues_pos.mp hp.transpose,
    fun hp ↦ hA.transpose.posSemidef_iff_eigenvalues_nonneg.mp hp.transpose⟩
  have he := hA.transpose.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at he
  change _ᴴ * _ * _ = _ at he
  rw [pull,he,diagonal_transpose]
  rfl

end ANNS.ChapterIII.OneOne
