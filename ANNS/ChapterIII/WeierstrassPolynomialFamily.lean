module

public import ANNS.ChapterIII.WeierstrassPolynomialBasic
public import ANNS.ChapterIII.WeierstrassHeightFlags

/-! # Real polynomial families in the root and cut models

A fixed nonzero leading coefficient allows a global monic normalization.
The cut polynomials only need a uniform strict degree bound.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Polynomial ANNS.RootContinuity
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

private theorem eval_range_of_bound {d : ℕ} (p : Polynomial ℝ) (hp : p.natDegree < d)
    (t : ℝ) : p.eval t = ∑ k ∈ Finset.range d, p.coeff k * t ^ k := by
  rw [eval_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hp))
  intro k _ hk
  have h : p.natDegree < k := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hk))
  rw [coeff_eq_zero_of_natDegree_lt h,zero_mul]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem real_monic_family {P : V → Polynomial ℝ} {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hp : ∀ x, (P x).natDegree ≤ n ∧ (P x).coeff n = c)
    (ha : ∀ k, IsRealPolynomial (fun x => (P x).coeff k)) :
    ∃ A : V → Fin n → ℝ, (∀ i, IsRealPolynomial (fun x => A x i)) ∧
      (∀ x t, (P x).eval t = 0 ↔ (x,(t : ℂ)) ∈ locus (fun y i => (A y i : ℂ))) ∧
      (∀ x z, (x,z) ∈ locus (fun y i => (A y i : ℂ)) →
        (x,star z) ∈ locus (fun y i => (A y i : ℂ))) := by
  let A (x : V) (i : Fin n) := c⁻¹ * (P x).coeff i.val
  let D (x : V) (k : ℕ) : ℂ := ↑(c⁻¹ * (P x).coeff k)
  have hD (x : V) : D x n = 1 := by
    unfold D
    rw [(hp x).2,inv_mul_cancel₀ hc,Complex.ofReal_one]
  have he (x : V) (z : ℂ) :
      (x,z) ∈ locus (fun y i => (A y i : ℂ)) ↔
        ∑ k ∈ Finset.range (n+1), D x k * z ^ k = 0 := by
    change (coefficientPolynomial (fun i : Fin n => D x i.val)).val.eval z = 0 ↔ _
    rw [← monic_family D x (hD x),Oka.coefficientPolynomial_eval_sum]
  refine ⟨A,fun i => (IsRealPolynomial.const c⁻¹).mul (ha i.val),?_,?_⟩
  · intro x t
    have hv : (↑(c⁻¹ * (P x).eval t) : ℂ) =
        ∑ k ∈ Finset.range (n+1), D x k * (t : ℂ) ^ k := by
      rw [eval_range_of_bound _ (Nat.lt_succ_of_le (hp x).1),Finset.mul_sum]
      simp only [D,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]
    rw [he,← hv,Complex.ofReal_eq_zero,mul_eq_zero,or_iff_right (inv_ne_zero hc)]
  intro x z hz
  apply (he x (star z)).mpr
  have h := congrArg (starRingEnd ℂ) ((he x z).mp hz)
  simpa only [D,Complex.star_def,map_sum,map_mul,map_pow,Complex.conj_ofReal,map_zero] using h

theorem real_cut_family {I : Type} {P : I → V → Polynomial ℝ} {d : ℕ}
    (hp : ∀ i x, (P i x).natDegree < d)
    (ha : ∀ i k, IsRealPolynomial (fun x => (P i x).coeff k)) :
    ∃ B : I → Fin d → V → ℝ, (∀ i j, IsRealPolynomial (B i j)) ∧
      (∀ i x t, (P i x).eval t = 0 ↔
        cutValue (fun i j y => (B i j y : ℂ)) i x (t : ℂ) = 0) := by
  let B (i : I) (j : Fin d) (x : V) := (P i x).coeff j.val
  refine ⟨B,fun i j => ha i j.val,?_⟩
  intro i x t
  have he : (P i x).eval t = ∑ j : Fin d, B i j x * t ^ j.val :=
    (eval_range_of_bound _ (hp i x) t).trans
      (Fin.sum_univ_eq_sum_range (fun k => (P i x).coeff k * t ^ k) d).symm
  rw [← Complex.ofReal_eq_zero,he]
  simp only [cutValue,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
