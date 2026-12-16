module

public import ANNS.ChapterII.GraphRayleighReduction

/-! # ANNS II.2.3 · Koike–Ueda, Lemma 3.3, the positive part and the boundary edge -/

@[expose] public section
noncomputable section
open Matrix Finset Metric
open scoped BigOperators

namespace ANNS.GraphMatrices.KU

variable {ι : Type*} [Fintype ι]
variable {A : Matrix ι ι ℝ} {r : ℝ} {x y : ι → ℝ}

def plus (x : ι → ℝ) := fun i ↦ max (x i) 0

omit [Fintype ι] in
theorem decompose (x : ι → ℝ) : x = plus x - plus (-x) := by
  funext i
  simp only [Pi.sub_apply,plus,Pi.neg_apply]
  rcases le_total (x i) 0 with hi | hi
  · rw [max_eq_right hi,max_eq_left (neg_nonneg.mpr hi)];ring
  · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi),sub_zero]

theorem bilinear_flip (hA : GraphMatrix A) (v w : ι → ℝ) :
    dotProduct v (A.mulVec w) = dotProduct w (A.mulVec v) := by
  have ht : Aᵀ = A := Matrix.ext fun i j ↦ hA.symmetric j i
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,ht,dotProduct_comm]

theorem mixed_nonnegative (hA : GraphMatrix A) (x : ι → ℝ) :
    0 ≤ dotProduct (plus x) (A.mulVec (plus (-x))) := by
  apply sum_nonneg
  intro i _
  by_cases hi : 0 < x i
  · apply mul_nonneg (le_max_right _ _)
    apply sum_nonneg
    intro j _
    by_cases h : i = j
    · subst j
      simp [plus,max_eq_right (neg_nonpos.mpr hi.le)]
    exact mul_nonneg (hA.offdiag_nonneg _ _ h) (le_max_right _ _)
  simp [plus,max_eq_right (le_of_not_gt hi)]

/-- Equation (3) in the proof of [KUed2, Lemma 3.3]. -/
theorem expand_difference (hA : GraphMatrix A) (v w : ι → ℝ) :
    dotProduct (v-w) (A.mulVec (v-w)) =
      dotProduct v (A.mulVec v) + dotProduct w (A.mulVec w) -
        2 * dotProduct v (A.mulVec w) := by
  rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,bilinear_flip hA w v]
  ring

theorem null_parts (hA : GraphMatrix A) (hn : ∀ v,dotProduct v (A.mulVec v) ≤ 0)
    (hx : A.mulVec x = 0) :
    dotProduct (plus x) (A.mulVec (plus x)) = 0 ∧
    dotProduct (plus (-x)) (A.mulVec (plus (-x))) = 0 ∧
    dotProduct (plus x) (A.mulVec (plus (-x))) = 0 := by
  have e := expand_difference hA (plus x) (plus (-x))
  rw [← decompose,hx,dotProduct_zero] at e
  have hv := hn (plus x)
  have hw := hn (plus (-x))
  have h := mixed_nonnegative hA x
  exact ⟨by linarith,by linarith,by linarith⟩

theorem crossing (hA : GraphMatrix A)
    (h : ∃ i,0 < x i) (hx : ¬Positive x) : ∃ i,0 < A.mulVec (plus x) i := by
  unfold Positive at hx
  push Not at hx
  obtain ⟨i,hi,j,hj,hij⟩ := hA.connected {i | 0 < x i} h
    (by obtain ⟨k,hk⟩ := hx;exact ⟨k,not_lt.mpr hk⟩)
  change 0 < x i at hi
  have hj' : x j ≤ 0 := le_of_not_gt hj
  refine ⟨j,lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k ↦ A j k * plus x k) ?_
    (mem_univ i))⟩
  · exact mul_pos (by rwa [hA.symmetric j i]) (hi.trans_le (le_max_left _ _))
  intro k _
  by_cases he : j = k
  · subst k; simp [plus,max_eq_right hj']
  exact mul_nonneg (hA.offdiag_nonneg _ _ he) (le_max_right _ _)

theorem perturb [DecidableEq ι] (hA : GraphMatrix A) (hx : dotProduct x (A.mulVec x) = 0)
    {j : ι} (hj : 0 < A.mulVec x j) :
    ∃ ε : ℝ,0 < ε ∧ let v := x + ε • Pi.single j (1 : ℝ); 0 < dotProduct v (A.mulVec v) := by
  let e : ι → ℝ := Pi.single j 1
  let q := dotProduct e (A.mulVec e)
  let c := dotProduct e (A.mulVec x)
  have hc : 0 < c := by simpa [c,e,single_dotProduct] using hj
  have hd : 0 < |q|+1 := by positivity
  let ε := c/(|q|+1)
  have hp : 0 < ε := div_pos hc hd
  have hh : ε * (|q|+1) = c := div_mul_cancel₀ _ hd.ne'
  have he : 0 < 2*c + ε*q := by nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs q) hp.le]
  refine ⟨ε,hp,?_⟩
  change 0 < dotProduct (x + ε • e) (A.mulVec (x + ε • e))
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,hx,bilinear_flip hA x e]
  simp only [smul_eq_mul]
  change 0 < 0 + ε*c + (ε*c + ε*(ε*q))
  linarith [mul_pos hp he]

theorem positive_of_some [DecidableEq ι] (hA : GraphMatrix A)
    (hn : ∀ v,dotProduct v (A.mulVec v) ≤ 0) (hx : A.mulVec x = 0)
    (h : ∃ i,0 < x i) : Positive x := by
  by_contra H
  obtain ⟨_,hj⟩ := crossing hA h H
  obtain ⟨ε,_,he⟩ := perturb hA (null_parts hA hn hx).1 hj
  exact (hn _).not_gt he

end ANNS.GraphMatrices.KU
