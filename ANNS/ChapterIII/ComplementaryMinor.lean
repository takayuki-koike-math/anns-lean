module

public import ANNS.ChapterIII.FrameCompletion

/-! # ANNS III.1.7. Complementary minors and the positive determinant factor -/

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

omit [Fintype N] [Fintype P] [Fintype Q] [DecidableEq N] [DecidableEq P] [DecidableEq Q] in
theorem rows_decomp (S : Matrix N N ℂ) :
    ∃ C : Matrix P N ℂ, ∃ A : Matrix Q N ℂ, S = rows e C A := by
  refine ⟨S.submatrix (e ∘ Sum.inl) id,S.submatrix (e ∘ Sum.inr) id,?_⟩
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i <;> simp [rows]

omit [Fintype N] [Fintype P] [Fintype Q] [DecidableEq N] [DecidableEq P] [DecidableEq Q] in
theorem cols_decomp (S : Matrix N N ℂ) :
    ∃ M : Matrix N P ℂ, ∃ B : Matrix N Q ℂ, S = cols e M B := by
  refine ⟨S.submatrix id (e ∘ Sum.inl),S.submatrix id (e ∘ Sum.inr),?_⟩
  ext i j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j <;> simp [cols]

theorem complementary_minor {C : Matrix P N ℂ} {A : Matrix Q N ℂ}
    {M : Matrix N P ℂ} {B : Matrix N Q ℂ}
    (hinv : rows e C A * cols e M B = 1) (L : Matrix P N ℂ) :
    (rows e L A).det * (cols e M B).det = (L * M).det := by
  have he : fromBlocks (C*M) (C*B) (A*M) (A*B) = 1 := by
    rw [rows_mul_cols] at hinv
    have h := congrArg (fun S : Matrix N N ℂ ↦ S.submatrix e e) hinv
    simpa only [submatrix_submatrix,Equiv.symm_comp_self,submatrix_id_id,submatrix_one_equiv] using h
  rw [← fromBlocks_one,fromBlocks_inj] at he
  rw [← det_mul,rows_mul_cols,det_submatrix_equiv_self,he.2.2.1,he.2.2.2,
    det_fromBlocks_zero₂₁,det_one,mul_one]

theorem pull_as_wedge (M : Matrix N P ℂ) (h : LinearIndependent ℂ M.col) :
    ∃ (A : Matrix Q N ℂ) (r : ℂ), r ≠ 0 ∧ ∀ L : Matrix P N ℂ,
      (L*M).det = (rows e L A).det * r := by
  obtain ⟨B,hB⟩ := extend_cols e M h
  obtain ⟨C,A,hA⟩ := rows_decomp e (cols e M B)⁻¹
  have he := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)
  rw [hA] at he
  exact ⟨A,_,hB,fun L ↦ (complementary_minor e he L).symm⟩

theorem wedge_as_pull (A : Matrix Q N ℂ) {C : Matrix P N ℂ} (h : (rows e C A).det ≠ 0) :
    ∃ (M : Matrix N P ℂ) (r : ℂ), r ≠ 0 ∧ ∀ L : Matrix P N ℂ,
      (rows e L A).det = (L*M).det * r := by
  obtain ⟨M,B,hB⟩ := cols_decomp e (rows e C A)⁻¹
  have he := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)
  rw [hB] at he
  refine ⟨M,_,h,fun L ↦ ?_⟩
  have hp : (cols e M B).det * (rows e C A).det = 1 := by
    rw [mul_comm,← det_mul,he,det_one]
  rw [← complementary_minor e he L,mul_assoc,hp,mul_one]

end ANNS.ChapterIII.Positivity
