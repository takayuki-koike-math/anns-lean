module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Determinant

/-! # ANNS III.1.7. Completing the independent columns and separating the rank deficient case -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Positivity

open Complex
open scoped ComplexConjugate Classical

open Matrix Module
open scoped Matrix ComplexOrder

variable {N P Q : Type} [Fintype N] [Fintype P] [Fintype Q]
    [DecidableEq N] [DecidableEq P] [DecidableEq Q] (e : P ⊕ Q ≃ N)

def rows (C : Matrix P N ℂ) (A : Matrix Q N ℂ) : Matrix N N ℂ :=
  (C.fromRows A).submatrix e.symm id

def cols (M : Matrix N P ℂ) (B : Matrix N Q ℂ) : Matrix N N ℂ :=
  (M.fromCols B).submatrix id e.symm

omit [Fintype P] [Fintype Q] [DecidableEq N] [DecidableEq P] [DecidableEq Q] in
theorem rows_mul_cols (C : Matrix P N ℂ) (A : Matrix Q N ℂ)
    (M : Matrix N P ℂ) (B : Matrix N Q ℂ) :
    rows e C A * cols e M B =
      (fromBlocks (C*M) (C*B) (A*M) (A*B)).submatrix e.symm e.symm := by
  rw [rows,cols,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,fromRows_mul_fromCols]

omit [DecidableEq P] [DecidableEq Q] in
theorem extend_cols (M : Matrix N P ℂ) (h : LinearIndependent ℂ M.col) :
    ∃ B : Matrix N Q ℂ, (cols e M B).det ≠ 0 := by
  let S := Basis.sumExtendIndex h
  let b := Basis.sumExtend h
  have : Finite (P ⊕ ↥S) := b.linearIndependent.finite
  have : Finite ↥S := Finite.of_injective (Sum.inr : ↥S → P ⊕ ↥S) Sum.inr_injective
  let _ : Fintype ↥S := Fintype.ofFinite _
  have hc : Fintype.card Q = Fintype.card ↥S := by
    have h1 : Module.finrank ℂ (N → ℂ) = Fintype.card (P ⊕ ↥S) := Module.finrank_eq_card_basis b
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ N),← Fintype.card_congr e,
      Fintype.card_sum,Fintype.card_sum] at h1
    exact Nat.add_left_cancel h1
  let u := Fintype.equivOfCardEq hc
  let b' := b.reindex ((Equiv.sumCongr (Equiv.refl P) u.symm).trans e)
  let B : Matrix N Q ℂ := .of fun i j ↦ b (Sum.inr (u j)) i
  refine ⟨B,?_⟩
  have hu := (Pi.basisFun ℂ N).isUnit_det b'
  rw [Basis.det_apply] at hu
  suffices cols e M B = (Pi.basisFun ℂ N).toMatrix b' by rw [this]; exact hu.ne_zero
  ext i j
  rw [Basis.toMatrix_apply,Pi.basisFun_repr]
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl j =>
    simp [cols,b']
    change M i j = b (Sum.inl j) i
    simp only [b,Basis.sumExtend,Basis.reindex_apply,Equiv.symm_symm,Basis.extend_apply_self]
    rfl
  | inr j =>
    simp [cols,b',B]
    rfl

omit [DecidableEq N] in
theorem minors_zero {M : Matrix N P ℂ} (h : ¬LinearIndependent ℂ M.col) (C : Matrix P N ℂ) :
    (C*M).det = 0 := by
  by_contra hn
  exact h (LinearIndependent.of_comp C.mulVecLin (linearIndependent_cols_of_det_ne_zero hn))

end ANNS.ChapterIII.Positivity
