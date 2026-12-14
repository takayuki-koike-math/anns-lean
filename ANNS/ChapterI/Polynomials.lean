module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.Tactic

/-!
# ANNS I.1: polynomials

Numbering refers to ANNS version 1.2. These results have no external mathematical inputs.
The Liouville estimate is slightly stronger than the printed formulation: the integer
polynomial need not have minimal degree.
-/

@[expose] public section

open Polynomial

namespace ANNS.ChapterI

/-- ANNS Theorem I.1.1, existence of a complex root. -/
theorem theorem_1_1_exists_root (p : ℂ[X]) (hp : 0 < p.degree) :
    ∃ z : ℂ, p.IsRoot z :=
  Complex.exists_root hp

/-- ANNS Theorem I.1.1, factorization of a monic polynomial with multiplicities. -/
theorem theorem_1_1_factorization (p : ℂ[X]) (hp : p.Monic) :
    p = (p.roots.map (fun z => X - C z)).prod :=
  (IsAlgClosed.splits p).eq_prod_roots_of_monic hp

/-- ANNS Lemma I.1.2, with an arbitrary nonnegative upper bound for the coefficients.
Taking `M` to be their maximum gives exactly the printed estimate. -/
theorem lemma_1_2 (p : ℂ[X]) (hp : p.Monic) (M : NNReal)
    (hM : ∀ j < p.natDegree, ‖p.coeff j‖₊ ≤ M)
    {z : ℂ} (hz : p.IsRoot z) : ‖z‖₊ ≤ 1 + M := by
  have hbound : p.cauchyBound ≤ 1 + M := by
    unfold Polynomial.cauchyBound
    rw [hp.leadingCoeff, nnNorm_one, div_one, add_comm]
    gcongr
    exact Finset.sup_le fun j hj => hM j (Finset.mem_range.mp hj)
  exact (hz.norm_lt_cauchyBound hp.ne_zero).le.trans hbound

/-- Real-valued version of ANNS Lemma I.1.2. -/
theorem lemma_1_2_real (p : ℂ[X]) (hp : p.Monic) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ M)
    {z : ℂ} (hz : p.IsRoot z) : ‖z‖ ≤ 1 + M := by
  exact_mod_cast lemma_1_2 p hp ⟨M,hM0⟩ hM hz

/-- ANNS Theorem I.1.4. Natural positive denominators parametrize the same fractions
as positive integer denominators in the text. Minimality of the polynomial is unnecessary. -/
theorem theorem_1_4 {α : ℝ} (hα : Irrational α) (p : ℤ[X]) (hp : p ≠ 0)
    (hroot : (p.map (algebraMap ℤ ℝ)).eval α = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ, ∀ q : ℕ, 0 < q →
      C / (q : ℝ) ^ p.natDegree ≤ |α - (a : ℝ) / q| := by
  obtain ⟨A, hA, h⟩ := Liouville.exists_pos_real_of_irrational_root hα hp hroot
  refine ⟨1 / A, one_div_pos.mpr hA, ?_⟩
  intro a q hq
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have hq' : (0 : ℝ) < (b + 1 : ℕ) := by positivity
  apply (div_le_iff₀ (pow_pos hq' _)).2
  apply (div_le_iff₀ hA).2
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, mul_assoc, mul_comm,
    mul_left_comm] using h a b

/-- ANNS Lemma I.1.5: a rational linear factor can be cleared with one integer scalar.
The equality is in `ℚ[X]`, so `X - C r` has a well-defined coefficient ring. -/
theorem lemma_1_5 (p : ℤ[X]) {r : ℚ} (hr : (p.map (Int.castRingHom ℚ)).IsRoot r) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ q : ℤ[X],
      C (N : ℚ) * p.map (Int.castRingHom ℚ) =
        (X - C r) * q.map (Int.castRingHom ℚ) := by
  obtain ⟨g,hg⟩ := (dvd_iff_isRoot.mpr hr)
  obtain ⟨N,hN,hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  refine ⟨N,mem_nonZeroDivisors_iff_ne_zero.mp hN,
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) g,?_⟩
  have hq' : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) g).map
      (Int.castRingHom ℚ) = N • g := by simpa using hq
  rw [hq',hg]
  have hcast : (algebraMap ℤ ℚ[X]) N = C (N : ℚ) := by simp
  simp only [Algebra.smul_def, hcast]
  ring

end ANNS.ChapterI
