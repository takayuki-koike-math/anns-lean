module

public import ANNS.ChapterIII.WeierstrassPolynomialFamily
public import ANNS.ChapterIII.WeierstrassPatchRules

/-! # Simultaneous root and cut data for a finite product

The product of the monic factors defines the root locus. Each original
factor gives a cut with coefficients padded to the common length N + 1,
where N is the degree of the product.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Polynomial ANNS.RootContinuity
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : I → E → Polynomial ℝ} {n : I → ℕ}

private theorem patched_coeff_product (hp : ∀ i k, Patch (fun x => (P i x).coeff k))
    (s : Finset I) (k : ℕ) : Patch (fun x => (∏ i ∈ s, P i x).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact Patch.const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,coeff_mul]
    exact Patch.sum _ (f := fun (uv : ℕ × ℕ) x =>
      (P i x).coeff uv.1 * (∏ j ∈ s, P j x).coeff uv.2)
      (fun uv _ => (hp i uv.1).mul (ih uv.2))

private theorem patched_eval_bound {N : ℕ} (p : Polynomial ℝ) (h : p.natDegree ≤ N)
    (t : ℝ) : p.eval t = ∑ j : Fin (N+1), p.coeff j.val * t ^ j.val := by
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k => p.coeff k * t ^ k) (N+1)).symm
  rw [eval_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro k _ hk
  have hk' : p.natDegree < k := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hk))
  rw [coeff_eq_zero_of_natDegree_lt hk',zero_mul]

theorem patched_product [Finite I]
    (hm : ∀ i x, (P i x).Monic ∧ (P i x).natDegree = n i)
    (hp : ∀ i k, Patch (fun x => (P i x).coeff k)) :
    ∃ (N d : ℕ) (A : E → Fin N → ℝ) (B : I → Fin d → E → ℝ),
      (∀ i, Patch (fun x => A x i)) ∧ (∀ i j, Patch (B i j)) ∧
      (∀ x z, (x,z) ∈ locus (fun y i => (A y i : ℂ)) →
        (x,star z) ∈ locus (fun y i => (A y i : ℂ))) ∧
      (∀ i x t, (P i x).eval t = 0 → (x,(t : ℂ)) ∈ locus (fun y i => (A y i : ℂ))) ∧
      (∀ i x t, (P i x).eval t = 0 ↔
        cutValue (fun i j y => (B i j y : ℂ)) i x (t : ℂ) = 0) := by
  let _ := Fintype.ofFinite I
  let N := ∑ i, n i
  let F (x : E) := ∏ i, P i x
  have hprod (x : E) (s : Finset I) :
      (∏ i ∈ s, P i x).Monic ∧ (∏ i ∈ s, P i x).natDegree = ∑ i ∈ s, n i := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,Finset.sum_empty]
      exact ⟨monic_one,natDegree_one⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      refine ⟨(hm i x).1.mul ih.1,?_⟩
      rw [natDegree_mul (hm i x).1.ne_zero ih.1.ne_zero,(hm i x).2,ih.2]
  have hF (x : E) : (F x).Monic ∧ (F x).natDegree = N := hprod x Finset.univ
  have hdeg (i : I) (x : E) : (P i x).natDegree ≤ N := by
    rw [(hm i x).2]
    exact Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let A (x : E) (j : Fin N) := (F x).coeff j.val
  let B (i : I) (j : Fin (N+1)) (x : E) := (P i x).coeff j.val
  let D (x : E) (k : ℕ) : ℂ := ↑((F x).coeff k)
  have hD (x : E) : D x N = 1 := by
    unfold D
    rw [← (hF x).2,(hF x).1.coeff_natDegree,Complex.ofReal_one]
  have he (x : E) (z : ℂ) :
      (x,z) ∈ locus (fun y i => (A y i : ℂ)) ↔
        ∑ k ∈ Finset.range (N+1), D x k * z ^ k = 0 := by
    change (coefficientPolynomial (fun j : Fin N => D x j.val)).val.eval z = 0 ↔ _
    rw [← monic_family D x (hD x),Oka.coefficientPolynomial_eval_sum]
  refine ⟨N,N+1,A,B,fun j => patched_coeff_product hp Finset.univ j.val,
    fun i j => hp i j.val,?_,?_,?_⟩
  · intro x z hz
    apply (he x (star z)).mpr
    have h := congrArg (starRingEnd ℂ) ((he x z).mp hz)
    simpa only [D,Complex.star_def,map_sum,map_mul,map_pow,Complex.conj_ofReal,map_zero] using h
  · intro i x t ht
    have hv : (↑((F x).eval t) : ℂ) = ∑ k ∈ Finset.range (N+1), D x k * (t : ℂ) ^ k := by
      rw [eval_eq_sum_range,(hF x).2]
      simp only [D,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
    rw [he,← hv,Complex.ofReal_eq_zero]
    unfold F
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ht
  intro i x t
  rw [← Complex.ofReal_eq_zero,patched_eval_bound _ (hdeg i x)]
  simp only [cutValue,B,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
