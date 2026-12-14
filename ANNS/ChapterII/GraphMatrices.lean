module

public import ANNS.Foundations

/-!
# ANNS II.2: matrices associated with connected graphs

This file proves the diagonal shift, the graph maximum principle, geometric simplicity,
and the real-vector sign criteria. The modular intermediate proofs use
`PositivePrincipalProperty`; `GraphSpectral` proves that property and exports unconditional
numbered theorems. `GraphInteger` proves the integer-vector refinement of II.2.2.
-/

@[expose] public section

open Matrix Finset

namespace ANNS.GraphMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Strict positivity in every coordinate, as in ANNS's `ℝⁿ₊`. -/
def Positive (v : ι → ℝ) : Prop := ∀ i, 0 < v i

/-- The eigenvector equation; nonzeroness is stated separately when needed. -/
def EigenAt (A : Matrix ι ι ℝ) (lam : ℝ) (v : ι → ℝ) : Prop := A.mulVec v = lam • v

/-- The largest real eigenvalue, with existence and maximality both recorded. -/
def GreatestEigenvalue (A : Matrix ι ι ℝ) (lam : ℝ) : Prop :=
  (∃ v, v ≠ 0 ∧ EigenAt A lam v) ∧
    ∀ μ v, v ≠ 0 → EigenAt A μ v → μ ≤ lam

/-- Conditions (P1)--(P3) of ANNS II.2. A subset and its complement encode a partition. -/
structure GraphMatrix (A : Matrix ι ι ℝ) : Prop where
  symmetric : ∀ i j, A i j = A j i
  offdiag_nonneg : ∀ i j, i ≠ j → 0 ≤ A i j
  connected : ∀ S : Set ι, S.Nonempty → Sᶜ.Nonempty →
    ∃ i ∈ S, ∃ j ∈ Sᶜ, 0 < A i j

/-- A modular statement of the positive principal eigenvector property.
It is proved by `perronFrobenius_proved` in `GraphSpectral`, not postulated. -/
def PositivePrincipalProperty (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  ∀ A : Matrix ι ι ℝ, GraphMatrix A → (∀ i, 0 ≤ A i i) →
    ∃ lam v, Positive v ∧ EigenAt A lam v ∧ GreatestEigenvalue A lam

omit [Fintype ι] [DecidableEq ι] in
theorem positive_ne_zero {v : ι → ℝ} (hv : Positive v) : v ≠ 0 := by
  intro h
  have := hv (Classical.arbitrary ι)
  simp [h] at this

omit [Nonempty ι] in
/-- Adding a scalar diagonal shifts the eigenvalue without changing the eigenvector. -/
theorem eigen_shift_iff (A : Matrix ι ι ℝ) (lam c : ℝ) (v : ι → ℝ) :
    EigenAt (A + c • 1) (lam + c) v ↔ EigenAt A lam v := by
  simp only [EigenAt, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    add_smul, add_right_cancel_iff]

omit [Fintype ι] [Nonempty ι] in
theorem graphMatrix_shift {A : Matrix ι ι ℝ} (hA : GraphMatrix A) (c : ℝ) :
    GraphMatrix (A + c • 1) := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp [Matrix.add_apply, h, Ne.symm h, hA.symmetric i j]
  · intro i j hij
    simpa [Matrix.add_apply, hij] using hA.offdiag_nonneg i j hij
  · intro S hS hSc
    obtain ⟨i,hi,j,hj,hij⟩ := hA.connected S hS hSc
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    refine ⟨i,hi,j,hj,?_⟩
    simpa [Matrix.add_apply,hne] using hij

/-- The diagonal shift in ANNS Mini-Exercise II.2.4, used to avoid an extra external input
for matrices whose diagonal entries are negative. -/
theorem exists_positive_principal (pf : PositivePrincipalProperty ι)
    {A : Matrix ι ι ℝ} (hA : GraphMatrix A) :
    ∃ lam v, Positive v ∧ EigenAt A lam v ∧ GreatestEigenvalue A lam := by
  let c : ℝ := ∑ i, |A i i|
  have hc : ∀ i, 0 ≤ (A + c • 1) i i := by
    intro i
    have hi : |A i i| ≤ c := Finset.single_le_sum (fun j _ => abs_nonneg (A j j)) (mem_univ i)
    have hi' := neg_le_abs (A i i)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith
  obtain ⟨μ,v,hv,he,hgreat⟩ := pf (A+c•1) (graphMatrix_shift hA c) hc
  have he' : EigenAt A (μ-c) v := by
    apply (eigen_shift_iff A (μ-c) c v).mp
    simpa using he
  refine ⟨μ-c,v,hv,he',⟨v,positive_ne_zero hv,he'⟩,?_⟩
  intro lam w hw hew
  have h := hgreat.2 (lam+c) w hw ((eigen_shift_iff A lam c w).mpr hew)
  linarith

omit [Nonempty ι] in
/-- Discrete strong maximum principle: a nonnegative eigenvector which vanishes somewhere
vanishes everywhere. The diagonal is unrestricted. -/
theorem eigen_nonneg_eq_zero {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} {w : ι → ℝ} (he : EigenAt A lam w) (hw : ∀ i, 0 ≤ w i)
    (hz : ∃ i, w i = 0) : w = 0 := by
  by_contra h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  obtain ⟨i,hi⟩ := hz
  obtain ⟨a,ha,b,hb,hab⟩ := hA.connected {k | w k = 0} ⟨i,hi⟩ ⟨j,hj⟩
  have ha' : w a = 0 := ha
  have hb' : 0 < w b := lt_of_le_of_ne (hw b) (Ne.symm hb)
  have hn : ∀ k, 0 ≤ A a k * w k := by
    intro k
    by_cases hak : a = k
    · subst k; simp [ha']
    · exact mul_nonneg (hA.offdiag_nonneg a k hak) (hw k)
  have hle : A a b * w b ≤ ∑ k, A a k * w k :=
    Finset.single_le_sum (fun k _ => hn k) (mem_univ b)
  have hzero : (∑ k, A a k * w k) = 0 := by
    simpa [EigenAt, Matrix.mulVec, dotProduct, ha'] using congr_fun he a
  have := mul_pos hab hb'
  linarith

/-- Simplicity is derived from positivity and graph connectedness; it is not part of the
external input. -/
theorem eigen_eq_smul_positive {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} {v u : ι → ℝ} (hv : Positive v) (he : EigenAt A lam v)
    (hu : EigenAt A lam u) : ∃ c : ℝ, u = c • v := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun k => u k / v k) Finset.univ_nonempty
  let c := u i / v i
  have hn : ∀ j, 0 ≤ (u-c•v) j := by
    intro j
    have h : c * v j ≤ u j := (le_div_iff₀ (hv j)).mp (hi j (mem_univ j))
    simpa using sub_nonneg.mpr h
  have hz : (u-c•v) i = 0 := by
    simp [c, div_mul_cancel₀ _ (ne_of_gt (hv i))]
  have hsub : EigenAt A lam (u-c•v) := by
    unfold EigenAt at *
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, he, hu, smul_sub,
      smul_smul, smul_smul, mul_comm c lam]
  have hzero := eigen_nonneg_eq_zero hA hsub hn ⟨i,hz⟩
  exact ⟨c, sub_eq_zero.mp hzero⟩

omit [DecidableEq ι] in
theorem positive_dot {v w : ι → ℝ} (hv : Positive v) (hw : Positive w) :
    0 < dotProduct v w :=
  Finset.sum_pos (fun i _ => mul_pos (hv i) (hw i)) Finset.univ_nonempty

omit [Nonempty ι] [DecidableEq ι] in
theorem dot_eigen {A : Matrix ι ι ℝ} (hs : ∀ i j, A i j = A j i)
    {lam : ℝ} {v : ι → ℝ} (he : EigenAt A lam v) (w : ι → ℝ) :
    dotProduct v (A.mulVec w) = lam * dotProduct v w := by
  have ht : Matrix.vecMul v A = A.mulVec v := by
    funext i
    apply Finset.sum_congr rfl
    intro j _
    change v j * A j i = A i j * v j
    rw [hs j i, mul_comm]
  rw [Matrix.dotProduct_mulVec, ht, he]
  simp [dotProduct, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
/-- A positive eigenvector determines all three sign criteria using symmetry alone. -/
theorem sign_positive {A : Matrix ι ι ℝ} (hs : ∀ i j, A i j = A j i)
    {lam : ℝ} {v : ι → ℝ} (hv : Positive v) (he : EigenAt A lam v) :
    0 < lam ↔ ∃ w, Positive w ∧ Positive (A.mulVec w) := by
  constructor
  · intro h
    refine ⟨v,hv,?_⟩
    intro i
    rw [he]
    exact mul_pos h (hv i)
  · rintro ⟨w,hw,haw⟩
    have hd := positive_dot hv hw
    have hpos := positive_dot hv haw
    rw [dot_eigen hs he w] at hpos
    nlinarith

omit [DecidableEq ι] in
theorem sign_zero {A : Matrix ι ι ℝ} (hs : ∀ i j, A i j = A j i)
    {lam : ℝ} {v : ι → ℝ} (hv : Positive v) (he : EigenAt A lam v) :
    lam = 0 ↔ ∃ w, Positive w ∧ A.mulVec w = 0 := by
  constructor
  · intro h
    exact ⟨v,hv,by simpa [EigenAt,h] using he⟩
  · rintro ⟨w,hw,haw⟩
    have hd := positive_dot hv hw
    have h := dot_eigen hs he w
    rw [haw, dotProduct_zero] at h
    nlinarith

omit [DecidableEq ι] in
theorem sign_negative {A : Matrix ι ι ℝ} (hs : ∀ i j, A i j = A j i)
    {lam : ℝ} {v : ι → ℝ} (hv : Positive v) (he : EigenAt A lam v) :
    lam < 0 ↔ ∃ w, Positive w ∧ Positive (-(A.mulVec w)) := by
  constructor
  · intro h
    refine ⟨v,hv,?_⟩
    intro i
    rw [he]
    change 0 < -(lam * v i)
    exact neg_pos.mpr (mul_neg_of_neg_of_pos h (hv i))
  · rintro ⟨w,hw,haw⟩
    have hd := positive_dot hv hw
    have hpos := positive_dot hv haw
    rw [dotProduct_neg, dot_eigen hs he w] at hpos
    nlinarith

end ANNS.GraphMatrices

namespace ANNS.ChapterII

open ANNS.GraphMatrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- ANNS Lemma II.2.1, conditional only on the explicitly stated PF-II.2.5 input. -/
theorem lemma_2_1_of_pf (pf : PositivePrincipalProperty ι) {A : Matrix ι ι ℝ}
    (hA : GraphMatrix A) {lam : ℝ} (hlam : GreatestEigenvalue A lam)
    {u : ι → ℝ} (hu : EigenAt A lam u) (hu0 : u ≠ 0) :
    Positive u ∨ Positive (-u) := by
  obtain ⟨μ,v,hv,he,hgreat⟩ := exists_positive_principal pf hA
  have hμ : μ = lam := le_antisymm (hlam.2 μ v (positive_ne_zero hv) he)
    (hgreat.2 lam u hu0 hu)
  subst μ
  obtain ⟨c,hc⟩ := eigen_eq_smul_positive hA hv he hu
  have hc0 : c ≠ 0 := by
    intro h
    apply hu0
    simp [hc,h]
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · right
    intro i
    rw [hc]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hneg (hv i))
  · left
    intro i
    rw [hc]
    exact mul_pos hpos (hv i)

/-- ANNS Proposition II.2.2(i)--(iii), real-vector statements.
The integer-vector refinement is not asserted here. -/
theorem proposition_2_2_real_of_pf (pf : PositivePrincipalProperty ι) {A : Matrix ι ι ℝ}
    (hA : GraphMatrix A) {lam : ℝ} (hlam : GreatestEigenvalue A lam) :
    (0 < lam ↔ ∃ w, Positive w ∧ Positive (A.mulVec w)) ∧
    (lam = 0 ↔ ∃ w, Positive w ∧ A.mulVec w = 0) ∧
    (lam < 0 ↔ ∃ w, Positive w ∧ Positive (-(A.mulVec w))) := by
  obtain ⟨μ,v,hv,he,hgreat⟩ := exists_positive_principal pf hA
  obtain ⟨u,hu0,hu⟩ := hlam.1
  have hμ : μ = lam := le_antisymm (hlam.2 μ v (positive_ne_zero hv) he)
    (hgreat.2 lam u hu0 hu)
  subst μ
  exact ⟨sign_positive hA.symmetric hv he, sign_zero hA.symmetric hv he,
    sign_negative hA.symmetric hv he⟩

end ANNS.ChapterII
