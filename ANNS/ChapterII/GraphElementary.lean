module

public import ANNS.ChapterII.GraphParts

/-! # ANNS II.2.3 · Koike–Ueda, Proposition 3.2, the largest ratio argument -/

@[expose] public section
noncomputable section
open Matrix Finset Metric
open scoped BigOperators

namespace ANNS.GraphMatrices.KU

variable {ι : Type*} [Fintype ι]
variable {A : Matrix ι ι ℝ} {r : ℝ} {x y : ι → ℝ}

omit [Fintype ι] in
theorem orient (hx : x ≠ 0) :
    (∃ i,0 < x i) ∨ (∃ i,0 < (-x) i) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  rcases lt_or_gt_of_ne hi with h|h
  · exact Or.inr ⟨i,neg_pos.mpr h⟩
  · exact Or.inl ⟨i,h⟩

theorem opposite (he : EigenAt A r x) : EigenAt A r (-x) := by
  rw [EigenAt,Matrix.mulVec_neg,he,smul_neg]

/-- Componentwise comparison at a point where x/y reaches a positive maximum.
The diagonal term is an equality, even for an arbitrary real diagonal. -/
theorem ratio_at_max (hA : GraphMatrix A) (hy : Positive y)
    (he : EigenAt A r x) (hx : ∃ i,0 < x i) :
    ∃ i, r * y i ≤ A.mulVec y i := by
  obtain ⟨k,hk⟩ := hx
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j ↦ x j / y j) univ_nonempty
  let t := x i / y i
  have ht : 0 < t := (div_pos hk (hy k)).trans_le (hi k (mem_univ _))
  have hti : t * y i = x i := div_mul_cancel₀ _ (hy i).ne'
  have hrow : A.mulVec x i ≤ t * A.mulVec y i := by
    simp only [Matrix.mulVec,dotProduct,mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_left_comm t]
    by_cases e : i = j
    · subst j;rw [hti]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hy j)).mp (hi j (mem_univ j)))
      (hA.offdiag_nonneg i j e)
  rw [he,Pi.smul_apply,smul_eq_mul,← hti,mul_left_comm] at hrow
  exact ⟨i,le_of_mul_le_mul_left hrow ht⟩

/-- For every eigenvalue, after possibly negating its eigenvector. -/
theorem comparison (hA : GraphMatrix A) (hy : Positive y) (he : EigenAt A r x)
    (hx : x ≠ 0) : ∃ i,r * y i ≤ A.mulVec y i :=
  (orient hx).elim (ratio_at_max hA hy he) (ratio_at_max hA hy (opposite he))

theorem all_negative (hA : GraphMatrix A) (hy : Positive y) (h : Positive (-(A.mulVec y)))
    (he : EigenAt A r x) (hx : x ≠ 0) : r < 0 := by
  obtain ⟨i,hi⟩ := comparison hA hy he hx
  exact neg_of_mul_neg_left (hi.trans_lt (neg_pos.mp (h i))) (hy i).le

theorem all_nonpositive (hA : GraphMatrix A) (hy : Positive y) (h : A.mulVec y = 0)
    (he : EigenAt A r x) (hx : x ≠ 0) : r ≤ 0 := by
  obtain ⟨i,hi⟩ := comparison hA hy he hx
  rw [h,Pi.zero_apply] at hi
  exact nonpos_of_mul_nonpos_left hi (hy i)

end ANNS.GraphMatrices.KU

namespace ANNS.ChapterII
open ANNS.GraphMatrices ANNS.GraphMatrices.KU
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The sign lemma by the decomposition and small perturbation of KUed2, pp.10–11. -/
theorem mini_exercise_2_3_sign {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} (hlam : GreatestEigenvalue A lam) {x : ι → ℝ}
    (he : EigenAt A lam x) (hx : x ≠ 0) : Positive x ∨ Positive (-x) := by
  obtain ⟨hb,he',hn⟩ := reduction hA hlam he
  rcases orient hx with h|h
  · exact Or.inl (positive_of_some hb hn he' h)
  · exact Or.inr (positive_of_some hb hn (by rw [Matrix.mulVec_neg,he',neg_zero]) h)

theorem mini_exercise_2_3_real {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} (hlam : GreatestEigenvalue A lam) :
    (0 < lam ↔ ∃ w, Positive w ∧ Positive (A.mulVec w)) ∧
    (lam = 0 ↔ ∃ w, Positive w ∧ A.mulVec w = 0) ∧
    (lam < 0 ↔ ∃ w, Positive w ∧ Positive (-(A.mulVec w))) := by
  obtain ⟨x,hx,he⟩ := hlam.1
  obtain ⟨v,hv,hev⟩ : ∃ v,Positive v ∧ EigenAt A lam v := by
    rcases mini_exercise_2_3_sign hA hlam he hx with h|h
    · exact ⟨x,h,he⟩
    · exact ⟨-x,h,opposite he⟩
  refine ⟨⟨fun hl ↦ ⟨v,hv,?_⟩,?_⟩,⟨fun hl ↦ ⟨v,hv,?_⟩,?_⟩,⟨fun hl ↦ ⟨v,hv,?_⟩,?_⟩⟩
  · rw [hev];exact fun i ↦ mul_pos hl (hv i)
  · rintro ⟨w,hw,h⟩
    exact lt_of_not_ge fun hle ↦ (positive_dot hw h).not_ge (nonpos_of_greatest hA hlam hle w)
  · rw [hev,hl,zero_smul]
  · rintro ⟨w,hw,h⟩
    exact le_antisymm (all_nonpositive hA hw h he hx)
      (hlam.2 0 _ (positive_ne_zero hw) (by simpa [EigenAt] using h))
  · rw [hev];exact fun i ↦ neg_pos.mpr (mul_neg_of_neg_of_pos hl (hv i))
  · rintro ⟨w,hw,h⟩
    exact all_negative hA hw h he hx

/-- Clear denominators after rational approximation for strict signs.
At zero choose an integral generator by the adjugate construction. -/
theorem mini_exercise_2_3_integer (A : Matrix ι ι ℤ)
    (hA : GraphMatrix (A.map (Int.cast : ℤ → ℝ)))
    {lam : ℝ} (hlam : GreatestEigenvalue (A.map (Int.cast : ℤ → ℝ)) lam) :
    (0 < lam ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ (∀ i, 0 < A.mulVec z i)) ∧
    (lam = 0 ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ A.mulVec z = 0) ∧
    (lam < 0 ↔ ∃ z : ι → ℤ, (∀ i, 0 < z i) ∧ (∀ i, A.mulVec z i < 0)) :=
  integerCriteria_of_real A hA (mini_exercise_2_3_real hA hlam)

end ANNS.ChapterII
