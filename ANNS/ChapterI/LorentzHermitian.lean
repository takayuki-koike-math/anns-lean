module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Order

/-! # The normal-form step of ANNS Lemma I.2.4

This module proves the geometric step in an explicit complex linear normal form.
`ANNS.ChapterI.HermitianSignature` constructs the necessary coordinates from
eigenvalue-sign counts and exports the full numbered statement for arbitrary bases.
-/

@[expose] public section

namespace ANNS.ChapterI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Hermitian form with one positive direction; linear in the first variable as in ANNS. -/
noncomputable def lorentzForm (x y : ℂ × E) : ℂ := inner ℂ y.1 x.1 - inner ℂ y.2 x.2

theorem lorentzForm_self_re (x : ℂ × E) :
    (lorentzForm x x).re = ‖x.1‖^2 - ‖x.2‖^2 := by
  simp [lorentzForm, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- Orthogonality to a positive vector is strictly negative away from zero. -/
theorem lorentzForm_negative_of_orthogonal {A D : ℂ × E}
    (hA : 0 < (lorentzForm A A).re) (hAD : lorentzForm A D = 0) (hD : D ≠ 0) :
    (lorentzForm D D).re < 0 := by
  rw [lorentzForm_self_re] at hA ⊢
  have hAnorm : ‖A.2‖ < ‖A.1‖ := by nlinarith [norm_nonneg A.1, norm_nonneg A.2]
  have hApos : 0 < ‖A.1‖ := lt_of_le_of_lt (norm_nonneg A.2) hAnorm
  have hinner : inner ℂ D.1 A.1 = inner ℂ D.2 A.2 := sub_eq_zero.mp hAD
  have hcross : ‖A.1‖ * ‖D.1‖ ≤ ‖A.2‖ * ‖D.2‖ := by
    calc
      ‖A.1‖ * ‖D.1‖ = ‖inner ℂ D.1 A.1‖ := by simp [RCLike.inner_apply]
      _ = ‖inner ℂ D.2 A.2‖ := congrArg norm hinner
      _ ≤ ‖D.2‖ * ‖A.2‖ := norm_inner_le_norm _ _
      _ = ‖A.2‖ * ‖D.2‖ := mul_comm _ _
  have hDpos : 0 < ‖D.2‖ := by
    by_contra hn
    have hz : ‖D.2‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    have hz' : ‖D.1‖ = 0 := by nlinarith [norm_nonneg D.1]
    exact hD (Prod.ext (norm_eq_zero.mp hz') (norm_eq_zero.mp hz))
  have hless : ‖D.1‖ < ‖D.2‖ := by nlinarith
  nlinarith [norm_nonneg D.1]

/-- ANNS I.2.4 in the normalized Hermitian space `ℂ × E`. -/
theorem lemma_2_4_normal_form {A D : ℂ × E}
    (hA : 0 < (lorentzForm A A).re) (hAD : lorentzForm A D = 0) :
    (lorentzForm D D).re ≤ 0 ∧ (lorentzForm D D = 0 ↔ D = 0) := by
  by_cases hD : D = 0
  · simp [hD, lorentzForm]
  · have hneg := lorentzForm_negative_of_orthogonal hA hAD hD
    refine ⟨hneg.le, ⟨?_, fun h => (hD h).elim⟩⟩
    intro hz
    rw [hz] at hneg
    exact (lt_irrefl 0 hneg).elim

/-- Transfer of I.2.4 along an explicitly given linear normal form.
For dimension `n`, take `E = EuclideanSpace ℂ (Fin (n-1))`. -/
theorem lemma_2_4_of_normal_form {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : V → V → ℂ) (e : V ≃ₗ[ℂ] (ℂ × E))
    (he : ∀ v w, h v w = lorentzForm (e v) (e w)) (A D : V)
    (hA : 0 < (h A A).re) (hAD : h A D = 0) :
    (h D D).re ≤ 0 ∧ (h D D = 0 ↔ D = 0) := by
  simp only [he] at hA hAD ⊢
  simpa using lemma_2_4_normal_form hA hAD

end ANNS.ChapterI
