module

public import Mathlib.Analysis.Matrix.Order

/-! # ANNS Mini-Exercises I.2.1 and I.2.2

We use the positive-semidefinite quadratic-form criterion and the continuous
functional calculus. The Appendix solutions are on printed p. 789.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder
open Matrix

namespace ANNS.ChapterI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A zero diagonal entry of a positive semidefinite matrix forces its column to vanish. -/
theorem column_eq_zero_of_diagonal_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (i : ι) (hi : A i i = 0) (j : ι) : A j i = 0 := by
  have hquad : star (Pi.single i (1 : ℂ)) ⬝ᵥ A *ᵥ Pi.single i 1 = 0 := by
    simpa using hi
  have hzero := hA.dotProduct_mulVec_zero_iff.mp hquad
  simpa using congrFun hzero j

/-- The corresponding row vanishes as well, by Hermitian symmetry. -/
theorem row_eq_zero_of_diagonal_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (i : ι) (hi : A i i = 0) (j : ι) : A i j = 0 := by
  rw [← hA.isHermitian.apply i j, column_eq_zero_of_diagonal_eq_zero hA i hi j, star_zero]

/-- ANNS Mini-Exercise I.2.1, for any subset of indices.
Take `S = {j | ℓ ≤ j.val}` for the last `n-ℓ` rows in zero-based indexing. -/
theorem mini_exercise_2_1 {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (S : Set ι)
    (hdiag : ∀ i ∈ S, A i i = 0) (i j : ι) (hij : i ∈ S ∨ j ∈ S) : A i j = 0 := by
  rcases hij with hi | hj
  · exact row_eq_zero_of_diagonal_eq_zero hA i (hdiag i hi) j
  · exact column_eq_zero_of_diagonal_eq_zero hA j (hdiag j hj) i

/-- The standard positive square root is itself positive definite when the matrix is. -/
theorem positive_sqrt_posDef {H : Matrix ι ι ℂ} (hH : H.PosDef) : (CFC.sqrt H).PosDef :=
  (CFC.sqrt_nonneg H).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff H hH.posSemidef.nonneg).mpr hH.isUnit)

/-- ANNS Mini-Exercise I.2.2: existence and uniqueness of the positive definite square root. -/
theorem mini_exercise_2_2 {H : Matrix ι ι ℂ} (hH : H.PosDef) :
    ∃! A : Matrix ι ι ℂ, A.PosDef ∧ A^2 = H := by
  refine ⟨CFC.sqrt H, ⟨positive_sqrt_posDef hH, CFC.sq_sqrt H hH.posSemidef.nonneg⟩, ?_⟩
  intro B hB
  rw [← hB.2, CFC.sqrt_sq B hB.1.posSemidef.nonneg]

end ANNS.ChapterI
