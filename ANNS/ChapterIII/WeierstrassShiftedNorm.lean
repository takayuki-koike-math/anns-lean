module

public import ANNS.ChapterIII.WeierstrassPolynomialFamily
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # Real polynomials detecting shifted complex roots

The squared norm gives a monic real polynomial of twice the degree.
Bounds and coefficients at the bounds are tracked separately, including
when the sum of the lower terms is empty.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Polynomial ANNS.RootContinuity
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {R : Type} [CommRing R] {n : ℕ}

def shiftedSum (c : R) (a : Fin n → R) : Polynomial R :=
  ∑ j, C (a j) * (X - C c) ^ j.val

def shiftedNorm (c : R) (a b : Fin n → R) : Polynomial R :=
  ((X - C c)^n + shiftedSum c a)^2 + (shiftedSum c b)^2

private theorem shiftedSum_degree_coeff (c : ℝ) (a : Fin n → ℝ) :
    (shiftedSum c a).natDegree ≤ n ∧ (shiftedSum c a).coeff n = 0 := by
  have hd (i : Fin n) : (C (a i) * (X - C c)^i.val).natDegree < n := by
    have h : ((X - C c)^i.val).natDegree ≤ i.val := by
      simp
    exact (natDegree_C_mul_le _ _).trans_lt (h.trans_lt i.isLt)
  unfold shiftedSum
  constructor
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ => (hd i).le
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => coeff_eq_zero_of_natDegree_lt (hd i)

theorem shifted_monic (c : ℝ) (a b : Fin n → ℝ) :
    (shiftedNorm c a b).Monic ∧ (shiftedNorm c a b).natDegree = 2*n := by
  let p := (X - C c)^n + shiftedSum c a
  let q := shiftedSum c b
  have hx : (X - C c).natDegree ≤ 1 := by simp [natDegree_sub_C]
  have hd : ((X - C c)^n).natDegree ≤ n := by simp
  have hc : ((X - C c)^n).coeff n = 1 := by
    have h1 : (X - C c).coeff 1 = 1 := by simp [coeff_X]
    simpa only [mul_one,one_mul,h1,one_pow] using coeff_pow_of_natDegree_le (m := n) hx
  obtain ⟨ha,ha'⟩ := shiftedSum_degree_coeff c a
  have hp : p.natDegree ≤ n := (natDegree_add_le _ _).trans (max_le hd ha)
  have hp' : p.coeff n = 1 := by
    unfold p
    rw [coeff_add,hc,ha',add_zero]
  have hq : q.natDegree ≤ n ∧ q.coeff n = 0 := shiftedSum_degree_coeff c b
  have hbound : (shiftedNorm c a b).natDegree ≤ 2*n := by
    change (p^2 + q^2).natDegree ≤ 2*n
    rw [pow_two,pow_two,two_mul]
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hp hp))
      (natDegree_mul_le.trans (Nat.add_le_add hq.1 hq.1)))
  have htop : (shiftedNorm c a b).coeff (2*n) = 1 := by
    change (p^2 + q^2).coeff (2*n) = 1
    rw [pow_two,pow_two,two_mul,coeff_add,coeff_mul_add_eq_of_natDegree_le hp hp,
      coeff_mul_add_eq_of_natDegree_le hq.1 hq.1,hp',hq.2,one_mul,zero_mul,add_zero]
  have he := natDegree_eq_of_le_of_coeff_ne_zero hbound (by rw [htop]; exact one_ne_zero)
  refine ⟨?_,he⟩
  change (shiftedNorm c a b).coeff (shiftedNorm c a b).natDegree = 1
  rwa [he]

private theorem eval_with_leading_term (a : Fin n → ℂ) (z : ℂ) :
    (coefficientPolynomial a).val.eval z = z^n + ∑ j : Fin n, a j * z^j.val := by
  have h : (coefficientPolynomial a).val.Monic ∧ (coefficientPolynomial a).val.natDegree = n := by
    obtain ⟨w,hw⟩ := coefficients_surjective a
    rw [← hw,coefficientPolynomial_coefficients]
    exact ⟨rootPolynomial_monic w,rootPolynomial_natDegree w⟩
  have ht := h.1.coeff_natDegree
  rw [h.2] at ht
  rw [eval_eq_sum_range,h.2,Finset.sum_range_succ,ht,one_mul,add_comm]
  apply congrArg (z^n + ·)
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coefficientPolynomial_coeff]

theorem shifted_zero (c t : ℝ) (a : Fin n → ℂ) :
    (shiftedNorm c (fun i => (a i).re) (fun i => (a i).im)).eval t = 0 ↔
      (coefficientPolynomial a).val.eval (↑(t-c) : ℂ) = 0 := by
  have he : (shiftedNorm c (fun i => (a i).re) (fun i => (a i).im)).eval t =
      Complex.normSq ((coefficientPolynomial a).val.eval (↑(t-c) : ℂ)) := by
    rw [eval_with_leading_term,Complex.normSq_apply]
    simp only [shiftedNorm,shiftedSum,eval_add,eval_pow,eval_finsetSum,eval_mul,eval_sub,
      eval_X,eval_C,← Complex.ofReal_pow,Complex.add_re,Complex.add_im,Complex.re_sum,
      Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,sub_zero,pow_two]
  rw [he,Complex.normSq_eq_zero]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
