module

public import ANNS.ChapterI.CircleFourierCriterion
public import Mathlib.Analysis.PSeries

/-! # Absolute convergence of all subcritical circle Fourier derivatives

For natural orders, `m < k` is exactly the threshold `k > m + 1/2`.
The inverse derivative weight is in ℓ² by the integer p-series theorem;
mathlib's Hölder map then sends the normalized coefficients continuously
to ℓ¹. This proves absolute convergence with a bounded linear map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped lp Classical

namespace ANNS.CircleSobolev
open ANNS.CompactDiagonal

theorem abs_pow_le_rootWeight (m : ℕ) (n : ℤ) : |(n : ℝ)|^m ≤ rootWeight m n := by
  have ht : |(n : ℝ)|^(2*m) ≤ weight m n := by
    rw [weight_sum]
    exact Finset.single_le_sum (f := fun j : ℕ ↦ |(n : ℝ)|^(2*j))
      (fun j _ ↦ pow_nonneg (abs_nonneg _) (2*j))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have he : (|(n : ℝ)|^m)^2=|(n : ℝ)|^(2*m) := by rw [← pow_mul]; congr 1; omega
  have hr := rootWeight_sq m n
  have hp := rootWeight_pos m n
  nlinarith [sq_nonneg (|(n : ℝ)|^m-rootWeight m n)]

def differentiationMultiplier (k m : ℕ) (n : ℤ) : ℂ :=
  ((n : ℂ)*Complex.I)^m/(rootWeight k n : ℂ)

theorem differentiationMultiplier_norm (k m : ℕ) (n : ℤ) :
    ‖differentiationMultiplier k m n‖=|(n : ℝ)|^m/rootWeight k n := by
  simp only [differentiationMultiplier,norm_div,norm_pow,norm_mul,Complex.norm_I,mul_one]
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rootWeight_pos k n)]

theorem differentiationMultiplier_bound {k m : ℕ} (hmk : m < k) {n : ℤ} (hn : n ≠ 0) :
    ‖differentiationMultiplier k m n‖ ≤ 1/|(n : ℝ)| := by
  rw [differentiationMultiplier_norm]
  exact (div_le_div_of_nonneg_right (abs_pow_le_rootWeight m n) (rootWeight_pos k n).le).trans
    (rootWeight_ratio_tail hmk n (abs_pos.mpr (by exact_mod_cast hn)))

theorem differentiationMultiplier_summable_sq {k m : ℕ} (hmk : m < k) :
    Summable (fun n : ℤ ↦ ‖differentiationMultiplier k m n‖^2) := by
  apply (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h := differentiationMultiplier_bound hmk hn
  have hi : 0 ≤ 1/|(n : ℝ)| := by positivity
  have he : (1/|(n : ℝ)|)^2=1/(n : ℝ)^2 := by rw [div_pow,one_pow,sq_abs]
  nlinarith [norm_nonneg (differentiationMultiplier k m n)]

def derivativeMultiplierL2 {k m : ℕ} (hmk : m < k) : L2 ℤ :=
  ⟨differentiationMultiplier k m,(memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using differentiationMultiplier_summable_sq hmk)⟩

def derivativeCoefficientsL1 {k m : ℕ} (hmk : m < k) : Space k →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 1 :=
  ((lp.holderL (p := 2) (q := 2) 1 (fun _ : ℤ ↦ ContinuousLinearMap.mul ℂ ℂ)
    (K := 1) (fun _ ↦ ContinuousLinearMap.opNorm_mul_le ℂ ℂ)) (derivativeMultiplierL2 hmk)).comp
      (normalizedEquiv k).toContinuousLinearEquiv.toContinuousLinearMap

theorem derivativeCoefficientsL1_apply {k m : ℕ} (hmk : m < k) (u : Space k) (n : ℤ) :
    derivativeCoefficientsL1 hmk u n=((n : ℂ)*Complex.I)^m*coefficient k u n := by
  change differentiationMultiplier k m n*normalizedEquiv k u n=_
  simp only [differentiationMultiplier,coefficient,div_mul_eq_mul_div,mul_div_assoc]

theorem derivativeCoefficients_summable_norm {k m : ℕ} (hmk : m < k) (u : Space k) :
    Summable (fun n : ℤ ↦ ‖((n : ℂ)*Complex.I)^m*coefficient k u n‖) := by
  have h := (lp.memℓp (derivativeCoefficientsL1 hmk u)).summable (by norm_num)
  simpa only [ENNReal.toReal_one,Real.rpow_one,derivativeCoefficientsL1_apply] using h

end ANNS.CircleSobolev
