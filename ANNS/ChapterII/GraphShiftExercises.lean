module

public import ANNS.ChapterII.PerronFrobenius
public import ANNS.ChapterII.GraphInteger

/-!
# ANNS Mini-Exercises II.2.3 and II.2.4

The diagonal-shift proof follows Appendix pp. 871--872. The shift is an explicit
strictly positive real number. The normalized eigenvector is obtained by applying
the proved Theorem II.2.5 to the shifted matrix. The integer refinement uses the
proved rational-density and adjugate arguments, with the real sign criteria as an
explicit parameter. No spectral assertion is supplied as an external input.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace ANNS.GraphMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
/-- A concrete choice of the strictly positive shift requested in II.2.4. -/
noncomputable def positiveDiagonalShift (A : Matrix ι ι ℝ) : ℝ :=
  1 + ∑ i, |A i i|

omit [DecidableEq ι] [Nonempty ι] in
theorem positiveDiagonalShift_pos (A : Matrix ι ι ℝ) : 0 < positiveDiagonalShift A := by
  have h : 0 ≤ ∑ i, |A i i| := sum_nonneg fun i _ => abs_nonneg (A i i)
  unfold positiveDiagonalShift
  linarith

omit [Nonempty ι] in
theorem positiveDiagonalShift_diagonal (A : Matrix ι ι ℝ) (i : ι) :
    0 < (A + positiveDiagonalShift A • 1) i i := by
  have hi : |A i i| ≤ ∑ j, |A j j| :=
    single_le_sum (fun j _ => abs_nonneg (A j j)) (mem_univ i)
  have hi' := neg_le_abs (A i i)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, positiveDiagonalShift]
  linarith

omit [Nonempty ι] in
/-- The entire largest-eigenvalue predicate, not only a selected eigenvector,
is invariant under a scalar diagonal shift. -/
theorem greatestEigenvalue_shift_iff (A : Matrix ι ι ℝ) (lam c : ℝ) :
    GreatestEigenvalue (A + c • 1) (lam + c) ↔ GreatestEigenvalue A lam := by
  constructor
  · rintro ⟨⟨v, hv, he⟩, hmax⟩
    refine ⟨⟨v, hv, (eigen_shift_iff A lam c v).mp he⟩, ?_⟩
    intro μ w hw hew
    have h := hmax (μ + c) w hw ((eigen_shift_iff A μ c w).mpr hew)
    linarith
  · rintro ⟨⟨v, hv, he⟩, hmax⟩
    refine ⟨⟨v, hv, (eigen_shift_iff A lam c v).mpr he⟩, ?_⟩
    intro μ w hw hew
    have hew' : EigenAt A (μ - c) w :=
      (eigen_shift_iff A (μ - c) c w).mp (by simpa using hew)
    have h := hmax (μ - c) w hw hew'
    linarith

omit [DecidableEq ι] [Nonempty ι] in
theorem GreatestEigenvalue.unique {A : Matrix ι ι ℝ} {lam μ : ℝ}
    (h : GreatestEigenvalue A lam) (h' : GreatestEigenvalue A μ) : lam = μ := by
  obtain ⟨v, hv, he⟩ := h.1
  obtain ⟨w, hw, hew⟩ := h'.1
  exact le_antisymm (h'.2 lam v hv he) (h.2 μ w hw hew)

/-- Appendix II.2.4: obtain the normalized positive principal eigenvector by
applying all-clause Theorem II.2.5 to the explicitly shifted matrix. -/
theorem normalized_principal_from_shifted_theorem_2_5 {A : Matrix ι ι ℝ}
    (hA : GraphMatrix A) {lam : ℝ} (hlam : GreatestEigenvalue A lam) :
    ∃! v : ι → ℝ, Positive v ∧ EigenAt A lam v ∧ ‖v‖ = 1 := by
  let c := positiveDiagonalShift A
  obtain ⟨_, μ, hμ, _, _, hp, _⟩ := ANNS.ChapterII.theorem_2_5
    (graphMatrix_shift hA c) (fun i => (positiveDiagonalShift_diagonal A i).le)
  have heq : μ = lam + c :=
    hμ.unique ((greatestEigenvalue_shift_iff A lam c).mpr hlam)
  subst μ
  obtain ⟨v, ⟨hv, hev, hnv⟩, huniq⟩ := hp
  refine ⟨v, ⟨hv, (eigen_shift_iff A lam c v).mp hev, hnv⟩, ?_⟩
  rintro w ⟨hw, hew, hnw⟩
  exact huniq w ⟨hw, (eigen_shift_iff A lam c w).mpr hew, hnw⟩

/-- The integer step in the Appendix depends only on the three real criteria.
This separates rational approximation/denominator clearing and the rational
kernel argument from the choice of spectral proof. -/
theorem integerCriteria_of_real (A : Matrix ι ι ℤ)
    (hA : GraphMatrix (A.map (Int.cast : ℤ → ℝ))) {lam : ℝ}
    (hr : (0 < lam ↔ ∃ w, Positive w ∧ Positive ((A.map (Int.cast : ℤ → ℝ)).mulVec w)) ∧
      (lam = 0 ↔ ∃ w, Positive w ∧ (A.map (Int.cast : ℤ → ℝ)).mulVec w = 0) ∧
      (lam < 0 ↔ ∃ w, Positive w ∧ Positive (-((A.map (Int.cast : ℤ → ℝ)).mulVec w)))) :
    (0 < lam ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ (∀ i, 0 < A.mulVec z i)) ∧
    (lam = 0 ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ A.mulVec z = 0) ∧
    (lam < 0 ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ (∀ i, A.mulVec z i < 0)) := by
  let Ar := A.map (Int.cast : ℤ → ℝ)
  have hcast : ∀ (z : ι → ℤ) i, Ar.mulVec (fun k => (z k : ℝ)) i = (A.mulVec z i : ℝ) :=
    fun z i => ((Int.castRingHom ℝ).map_mulVec A z i).symm
  have hpos : ∀ (z : ι → ℤ), (∀ i, 0 < z i) → Positive (fun i => (z i : ℝ)) := by
    intro z hz i
    change (0 : ℝ) < (z i : ℝ)
    exact_mod_cast hz i
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨z, hz, haz⟩ := integer_witness_strict (hr.1.mp h)
    refine ⟨z, hz, ?_⟩
    intro i
    have hi := haz i
    rw [hcast] at hi
    exact_mod_cast hi
  · rintro ⟨z, hz, haz⟩
    apply hr.1.mpr
    refine ⟨_, hpos z hz, ?_⟩
    intro i
    rw [hcast]
    exact_mod_cast haz i
  · intro h
    obtain ⟨v, hv, he⟩ := hr.2.1.mp h
    exact integer_witness_kernel A hA hv (by simpa [EigenAt] using he)
  · rintro ⟨z, hz, haz⟩
    apply hr.2.1.mpr
    refine ⟨_, hpos z hz, ?_⟩
    funext i
    rw [hcast, haz]
    simp
  · intro h
    obtain ⟨z, hz, haz⟩ := integer_witness_strict (A := -Ar)
      (by simpa [Matrix.neg_mulVec] using hr.2.2.mp h)
    refine ⟨z, hz, ?_⟩
    intro i
    have hi := haz i
    rw [Matrix.neg_mulVec, Pi.neg_apply, hcast] at hi
    exact_mod_cast neg_pos.mp hi
  · rintro ⟨z, hz, haz⟩
    apply hr.2.2.mpr
    refine ⟨_, hpos z hz, ?_⟩
    intro i
    change 0 < -(Ar.mulVec (fun k => (z k : ℝ)) i)
    rw [hcast]
    apply neg_pos.mpr
    exact_mod_cast haz i

end ANNS.GraphMatrices

namespace ANNS.ChapterII

open ANNS.GraphMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- II.2.4, Lemma II.2.1 deduced from the shifted Theorem II.2.5. -/
theorem mini_exercise_2_4_sign {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} (hlam : GreatestEigenvalue A lam)
    {u : ι → ℝ} (hu : EigenAt A lam u) (hu0 : u ≠ 0) :
    Positive u ∨ Positive (-u) := by
  obtain ⟨p, ⟨hp, hep, _⟩, _⟩ := normalized_principal_from_shifted_theorem_2_5 hA hlam
  obtain ⟨t, ht⟩ := eigen_eq_smul_positive hA hp hep hu
  have ht0 : t ≠ 0 := by
    intro h
    exact hu0 (by simp [ht, h])
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · right
    intro i
    rw [ht]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hneg (hp i))
  · left
    intro i
    rw [ht]
    exact mul_pos hpos (hp i)

/-- II.2.4, the three real clauses of II.2.2 via the shifted positive eigenvector
and its Euclidean inner-product pairing. -/
theorem mini_exercise_2_4_real {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} (hlam : GreatestEigenvalue A lam) :
    (0 < lam ↔ ∃ w, Positive w ∧ Positive (A.mulVec w)) ∧
    (lam = 0 ↔ ∃ w, Positive w ∧ A.mulVec w = 0) ∧
    (lam < 0 ↔ ∃ w, Positive w ∧ Positive (-(A.mulVec w))) := by
  obtain ⟨p, ⟨hp, hep, _⟩, _⟩ := normalized_principal_from_shifted_theorem_2_5 hA hlam
  exact ⟨sign_positive hA.symmetric hp hep, sign_zero hA.symmetric hp hep,
    sign_negative hA.symmetric hp hep⟩

/-- II.2.4, including the integer refinement in Appendix p. 872. -/
theorem mini_exercise_2_4_integer (A : Matrix ι ι ℤ)
    (hA : GraphMatrix (A.map (Int.cast : ℤ → ℝ)))
    {lam : ℝ} (hlam : GreatestEigenvalue (A.map (Int.cast : ℤ → ℝ)) lam) :
    (0 < lam ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ (∀ i, 0 < A.mulVec z i)) ∧
    (lam = 0 ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ A.mulVec z = 0) ∧
    (lam < 0 ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ (∀ i, A.mulVec z i < 0)) :=
  integerCriteria_of_real A hA (mini_exercise_2_4_real hA hlam)

end ANNS.ChapterII
