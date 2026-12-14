module

public import ANNS.ChapterI.CircleSobolevWeights

/-! # Fourier weight bounds for the actual circle derivative

These estimates include frequency zero. At nonzero integral frequencies,
the inverse of the m-th derivative gains m Sobolev orders.
-/

@[expose] public section
noncomputable section
open Set Function
open scoped Classical

namespace ANNS.CircleSobolev

theorem weight_derivative_le (k m : ℕ) (n : ℤ) :
    |(n : ℝ)|^(2*m)*weight k n ≤ weight (k+m) n := by
  induction m with
  | zero => simp
  | succ m ih =>
      change |(n : ℝ)|^(2*(m+1))*weight k n ≤ 1+|(n : ℝ)|^2*weight (k+m) n
      have hp : |(n : ℝ)|^(2*(m+1))=|(n : ℝ)|^2*|(n : ℝ)|^(2*m) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp,mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

theorem weight_add_le_mul (k m : ℕ) (n : ℤ) : weight (k+m) n ≤ weight k n*weight m n := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
      rw [Nat.add_succ,weight,weight]
      have h := mul_le_mul_of_nonneg_left ih (sq_nonneg |(n : ℝ)|)
      nlinarith [one_le_weight k n]

theorem abs_frequency_one_le {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| := by
  have h : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  exact_mod_cast h

theorem weight_le_top_frequency (m : ℕ) {n : ℤ} (hn : n ≠ 0) :
    weight m n ≤ (m+1 : ℝ)*|(n : ℝ)|^(2*m) := by
  rw [weight_sum]
  calc
    _ ≤ ∑ _q ∈ Finset.range (m+1),|(n : ℝ)|^(2*m) := by
      apply Finset.sum_le_sum
      intro q hq
      exact pow_le_pow_right₀ (abs_frequency_one_le hn) (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))
    _ = _ := by simp

theorem weight_inverse_derivative_le (k m : ℕ) {n : ℤ} (hn : n ≠ 0) :
    weight (k+m) n ≤ (m+1 : ℝ)*|(n : ℝ)|^(2*m)*weight k n := by
  exact (weight_add_le_mul k m n).trans
    ((mul_le_mul_of_nonneg_left (weight_le_top_frequency m hn) (weight_nonneg k n)).trans_eq (mul_comm _ _))

theorem rootWeight_derivative_le (k m : ℕ) (n : ℤ) :
    rootWeight k n*|(n : ℝ)|^m ≤ rootWeight (k+m) n := by
  have hs := weight_derivative_le k m n
  rw [← rootWeight_sq,← rootWeight_sq] at hs
  have hp : |(n : ℝ)|^(2*m)=(|(n : ℝ)|^m)^2 := by rw [← pow_mul]; congr 1; omega
  rw [hp] at hs
  nlinarith [rootWeight_pos (k+m) n,rootWeight_pos k n,pow_nonneg (abs_nonneg (n : ℝ)) m]

theorem rootWeight_inverse_derivative_le (k m : ℕ) {n : ℤ} (hn : n ≠ 0) :
    rootWeight (k+m) n ≤ Real.sqrt (m+1)*rootWeight k n*|(n : ℝ)|^m := by
  have hs := weight_inverse_derivative_le k m hn
  rw [← rootWeight_sq,← rootWeight_sq] at hs
  have hp : |(n : ℝ)|^(2*m)=(|(n : ℝ)|^m)^2 := by rw [← pow_mul]; congr 1; omega
  rw [hp] at hs
  have ht : 0 ≤ Real.sqrt (m+1)*rootWeight k n*|(n : ℝ)|^m :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rootWeight_pos k n).le) (pow_nonneg (abs_nonneg _) _)
  have ht2 : (Real.sqrt (m+1)*rootWeight k n*|(n : ℝ)|^m)^2=
      (m+1 : ℝ)*(|(n : ℝ)|^m)^2*(rootWeight k n)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  nlinarith [rootWeight_pos (k+m) n]

end ANNS.CircleSobolev
