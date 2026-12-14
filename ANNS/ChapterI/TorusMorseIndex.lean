module

public import ANNS.ChapterI.TorusHeight
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! # The intrinsic negative indices of the four coordinate Hessians, ANNS I.8.11

The index uses mathlib's maximum dimension of a negative definite subspace.
Its identification with the negative weights is Sylvester's law of inertia.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Real Set
open scoped Matrix

namespace ANNS.TorusHeight

theorem diagonal_quadraticForm {n : ℕ} (w : Fin n → ℝ) :
    (Matrix.diagonal w).toQuadraticForm' = QuadraticMap.weightedSumSquares ℝ w := by
  ext x
  simp [Matrix.toQuadraticForm',Matrix.toLinearMap₂'_apply',Matrix.mulVec_diagonal,
    dotProduct,QuadraticMap.weightedSumSquares_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem index_at_critical {u v : ℝ} (hu : sin u=0) (hv : sin v=0) :
    sigNeg (hessian u v).toQuadraticForm' =
      {i : Fin 2 | ![-(2+cos v)*cos u,-cos v*cos u] i < 0}.ncard := by
  rw [hessian_diagonal hu hv,diagonal_quadraticForm,QuadraticForm.sigNeg_weightedSumSquares]

theorem four_indices :
    sigNeg (hessian 0 0).toQuadraticForm'=2 ∧
    sigNeg (hessian 0 π).toQuadraticForm'=1 ∧
    sigNeg (hessian π 0).toQuadraticForm'=0 ∧
    sigNeg (hessian π π).toQuadraticForm'=1 := by
  have h00 := index_at_critical (u := 0) (v := 0) (by simp) (by simp)
  have h0p := index_at_critical (u := 0) (v := π) (by simp) (by simp)
  have hp0 := index_at_critical (u := π) (v := 0) (by simp) (by simp)
  have hpp := index_at_critical (u := π) (v := π) (by simp) (by simp)
  rw [h00,h0p,hp0,hpp]
  have hA : {i : Fin 2 | ![-(2+cos 0)*cos 0,-cos 0*cos 0] i < 0}=univ := by
    ext i
    fin_cases i <;> norm_num
  have hB : {i : Fin 2 | ![-(2+cos π)*cos 0,-cos π*cos 0] i < 0}={0} := by
    ext i
    fin_cases i <;> norm_num
  have hC : {i : Fin 2 | ![-(2+cos 0)*cos π,-cos 0*cos π] i < 0}=∅ := by
    ext i
    fin_cases i <;> norm_num
  have hD : {i : Fin 2 | ![-(2+cos π)*cos π,-cos π*cos π] i < 0}={1} := by
    ext i
    fin_cases i <;> norm_num
  rw [hA,hB,hC,hD]
  simp

end ANNS.TorusHeight
