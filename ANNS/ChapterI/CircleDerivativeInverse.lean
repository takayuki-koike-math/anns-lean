module

public import ANNS.ChapterI.CircleSobolevDerivatives

/-! # The circle derivative inverse off the constant mode

Division by (i*n)^m at nonzero frequencies gains exactly m Sobolev
orders. The zero mode is retained separately. In particular the a priori
estimate is proved, including its lower-order remainder.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev
open CompactDiagonal

theorem rootWeight_zero (k : ℕ) : rootWeight k 0=1 := by
  cases k <;> simp [rootWeight,weight]

def inverseDerivativeFactor (k m : ℕ) (n : ℤ) : ℂ :=
  if n=0 then 0 else (rootWeight (k+m) n/rootWeight k n : ℝ)/((n : ℂ)*Complex.I)^m

theorem inverseDerivativeFactor_norm_le (k m : ℕ) (n : ℤ) :
    ‖inverseDerivativeFactor k m n‖ ≤ Real.sqrt (m+1) := by
  by_cases hn : n=0
  · simp [inverseDerivativeFactor,hn]
  have habs : 0 < |(n : ℝ)| := (zero_lt_one.trans_le (abs_frequency_one_le hn))
  have hnorm : ‖(n : ℂ)*Complex.I‖=|(n : ℝ)| := by
    rw [norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [inverseDerivativeFactor,ite_eq_right hn,norm_div,norm_pow,hnorm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rootWeight_ratio_nonneg (k+m) k n)]
  apply (div_le_iff₀ (pow_pos habs m)).mpr
  apply (div_le_iff₀ (rootWeight_pos k n)).mpr
  simpa only [mul_right_comm] using rootWeight_inverse_derivative_le k m hn

def inverseDerivative (k m : ℕ) : Space k →L[ℂ] Space (k+m) :=
  (normalizedEquiv (k+m)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonal (inverseDerivativeFactor k m) (Real.sqrt_nonneg _) (inverseDerivativeFactor_norm_le k m)).comp
      (normalizedEquiv k).toContinuousLinearEquiv.toContinuousLinearMap)

theorem inverseDerivative_coefficient (k m : ℕ) (u : Space k) (n : ℤ) :
    coefficient (k+m) (inverseDerivative k m u) n=
      if n=0 then 0 else coefficient k u n/((n : ℂ)*Complex.I)^m := by
  change (inverseDerivativeFactor k m n*normalizedEquiv k u n)/(rootWeight (k+m) n : ℂ)=_
  by_cases hn : n=0
  · simp [inverseDerivativeFactor,hn]
  · simp only [inverseDerivativeFactor,ite_eq_right hn,coefficient,Complex.ofReal_div]
    field_simp [rootWeight_complex_ne k n,rootWeight_complex_ne (k+m) n]

theorem inverseDerivative_norm_le (k m : ℕ) (u : Space k) :
    ‖inverseDerivative k m u‖ ≤ Real.sqrt (m+1)*‖u‖ := by
  change ‖(normalizedEquiv (k+m)).symm (diagonal (inverseDerivativeFactor k m) (Real.sqrt_nonneg _)
    (inverseDerivativeFactor_norm_le k m) (normalizedEquiv k u))‖ ≤ _
  rw [(normalizedEquiv (k+m)).symm.norm_map]
  simpa only [(normalizedEquiv k).norm_map] using
    (diagonal (inverseDerivativeFactor k m) (Real.sqrt_nonneg _)
      (inverseDerivativeFactor_norm_le k m)).le_of_opNorm_le (diagonal_norm_le _ _ _) (normalizedEquiv k u)

def constantMode (k : ℕ) : Space k →L[ℂ] Space k :=
  (normalizedEquiv k).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonal (fun n : ℤ ↦ if n=0 then 1 else 0) zero_le_one (fun n ↦ by split_ifs <;> simp)).comp
      (normalizedEquiv k).toContinuousLinearEquiv.toContinuousLinearMap)

theorem constantMode_coefficient (k : ℕ) (u : Space k) (n : ℤ) :
    coefficient k (constantMode k u) n=if n=0 then coefficient k u 0 else 0 := by
  change ((if n=0 then 1 else 0)*normalizedEquiv k u n)/(rootWeight k n : ℂ)=_
  by_cases hn : n=0 <;> simp [hn,coefficient]

theorem constantMode_norm_le_lower {k l : ℕ} (hkl : k ≤ l) (u : Space l) :
    ‖constantMode l u‖ ≤ ‖lower hkl u‖ := by
  rw [← (normalizedEquiv l).norm_map (constantMode l u),← (normalizedEquiv k).norm_map (lower hkl u)]
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro n
  change ‖(if n=0 then (1 : ℂ) else 0)*normalizedEquiv l u n‖ ≤
    ‖ratio k l n*normalizedEquiv l u n‖
  by_cases hn : n=0
  · simp [hn,ratio,rootWeight_zero]
  · simp only [ite_eq_right hn,zero_mul,norm_zero]
    positivity

theorem inverseDerivative_derivative (k m : ℕ) (u : Space (k+m)) :
    inverseDerivative k m (derivative k m u)+constantMode (k+m) u=u := by
  apply coefficient_injective (k+m)
  funext n
  rw [coefficient_add,inverseDerivative_coefficient,constantMode_coefficient,derivative_coefficient]
  by_cases hn : n=0
  · simp [hn]
  · simp only [ite_eq_right hn,add_zero]
    exact mul_div_cancel_left₀ _ (pow_ne_zero m (mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero))

theorem derivative_inverseDerivative (k m : ℕ) (u : Space k) :
    derivative k m (inverseDerivative k m u)+constantMode k u=u := by
  apply coefficient_injective k
  funext n
  rw [coefficient_add,derivative_coefficient,inverseDerivative_coefficient,constantMode_coefficient]
  by_cases hn : n=0
  · simp [hn]
  · simp only [ite_eq_right hn,add_zero]
    exact mul_div_cancel₀ _ (pow_ne_zero m (mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero))

theorem derivative_apriori (k m : ℕ) (u : Space (k+m)) :
    ‖u‖ ≤ (Real.sqrt (m+1)+1)*(‖derivative k m u‖+‖lower (Nat.le_add_right k m) u‖) := by
  calc
    _ = ‖inverseDerivative k m (derivative k m u)+constantMode (k+m) u‖ :=
      congrArg norm (inverseDerivative_derivative k m u).symm
    _ ≤ ‖inverseDerivative k m (derivative k m u)‖+‖constantMode (k+m) u‖ := norm_add_le _ _
    _ ≤ Real.sqrt (m+1)*‖derivative k m u‖+‖lower (Nat.le_add_right k m) u‖ :=
      add_le_add (inverseDerivative_norm_le k m _) (constantMode_norm_le_lower (Nat.le_add_right k m) u)
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg (m+1),norm_nonneg (derivative k m u),
      norm_nonneg (lower (Nat.le_add_right k m) u)]

end ANNS.CircleSobolev
