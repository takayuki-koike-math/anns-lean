module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

/-! # The exact Fourier weights of ANNS I.8.25

The squared weight is `sum_{m=0}^k |n|^(2m)`, including frequency zero.
For a strict drop of order, the quotient of square-root weights tends
uniformly to zero outside finite frequency sets.
-/

@[expose] public section
noncomputable section
open Set Function
open scoped Classical

namespace ANNS.CircleSobolev

def weight : ℕ → ℤ → ℝ
  | 0,_ => 1
  | k+1,n => 1+|(n : ℝ)|^2*weight k n

theorem weight_nonneg (k : ℕ) (n : ℤ) : 0 ≤ weight k n := by
  induction k with
  | zero => simp [weight]
  | succ k ih => simp only [weight]; positivity

theorem one_le_weight (k : ℕ) (n : ℤ) : 1 ≤ weight k n := by
  cases k with
  | zero => exact le_refl _
  | succ k => simpa only [weight,le_add_iff_nonneg_right] using mul_nonneg (sq_nonneg |(n : ℝ)|) (weight_nonneg k n)

theorem weight_pos (k : ℕ) (n : ℤ) : 0 < weight k n := lt_of_lt_of_le zero_lt_one (one_le_weight k n)

theorem weight_sum (k : ℕ) (n : ℤ) : weight k n=∑ m ∈ Finset.range (k+1),|(n : ℝ)|^(2*m) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
      rw [weight,ih]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [mul_zero,pow_zero]
      rw [Finset.mul_sum]
      have he : ∀ m : ℕ,|(n : ℝ)|^2*|(n : ℝ)|^(2*m)=|(n : ℝ)|^(2*(m+1)) := by
        intro m
        rw [← pow_add]
        congr 1
        omega
      simp_rw [he]
      exact add_comm _ _

theorem weight_mono {k l : ℕ} (hkl : k ≤ l) (n : ℤ) : weight k n ≤ weight l n := by
  rw [weight_sum,weight_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkl 1))
    (fun _ _ _ ↦ pow_nonneg (abs_nonneg _) _)

def rootWeight (k : ℕ) (n : ℤ) : ℝ := Real.sqrt (weight k n)

theorem rootWeight_pos (k : ℕ) (n : ℤ) : 0 < rootWeight k n := Real.sqrt_pos.mpr (weight_pos k n)

theorem rootWeight_sq (k : ℕ) (n : ℤ) : (rootWeight k n)^2=weight k n :=
  Real.sq_sqrt (weight_nonneg k n)

theorem one_le_rootWeight (k : ℕ) (n : ℤ) : 1 ≤ rootWeight k n := by
  simpa only [rootWeight,Real.sqrt_one] using Real.sqrt_le_sqrt (one_le_weight k n)

theorem rootWeight_mono {k l : ℕ} (hkl : k ≤ l) (n : ℤ) : rootWeight k n ≤ rootWeight l n :=
  Real.sqrt_le_sqrt (weight_mono hkl n)

theorem rootWeight_ratio_le_one {k l : ℕ} (hkl : k ≤ l) (n : ℤ) :
    rootWeight k n/rootWeight l n ≤ 1 :=
  (div_le_one (rootWeight_pos l n)).mpr (rootWeight_mono hkl n)

theorem rootWeight_ratio_nonneg (k l : ℕ) (n : ℤ) :
    0 ≤ rootWeight k n/rootWeight l n := div_nonneg (rootWeight_pos k n).le (rootWeight_pos l n).le

theorem rootWeight_ratio_tail {k l : ℕ} (hkl : k < l) (n : ℤ) (hn : 0 < |(n : ℝ)|) :
    rootWeight k n/rootWeight l n ≤ 1/|(n : ℝ)| := by
  have hw : |(n : ℝ)|^2*weight k n ≤ weight l n := by
    have hh := weight_mono hkl n
    change 1+|(n : ℝ)|^2*weight k n ≤ weight l n at hh
    linarith
  have hs : rootWeight k n*|(n : ℝ)| ≤ rootWeight l n := by
    have ha := rootWeight_sq k n
    have hb := rootWeight_sq l n
    have hp := rootWeight_pos l n
    nlinarith [sq_nonneg (rootWeight k n*|(n : ℝ)|-rootWeight l n)]
  exact (div_le_div_iff₀ (rootWeight_pos l n) hn).mpr (by simpa only [one_mul] using hs)

theorem exists_abs_frequency_cutoff (R : ℝ) :
    ∃ s : Finset ℤ,∀ n ∉ s,R < |(n : ℝ)| := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  refine ⟨Finset.Icc (-(N : ℤ)) N,?_⟩
  intro n hn
  have hout : n < -(N : ℤ) ∨ (N : ℤ) < n := by
    simpa only [Finset.mem_Icc,not_and_or,not_le] using hn
  rcases hout with h | h
  · have hh : (n : ℝ) < -(N : ℝ) := by exact_mod_cast h
    linarith [neg_le_abs (n : ℝ)]
  · have hh : (N : ℝ) < (n : ℝ) := by exact_mod_cast h
    exact hN.trans (hh.trans_le (le_abs_self _))

theorem rootWeight_ratio_decay {k l : ℕ} (hkl : k < l) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℤ,∀ n ∉ s,rootWeight k n/rootWeight l n ≤ ε := by
  obtain ⟨s,hs⟩ := exists_abs_frequency_cutoff (max 1 (1/ε))
  refine ⟨s,?_⟩
  intro n hn
  have hx : 0 < |(n : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _ |>.trans (hs n hn).le)
  apply (rootWeight_ratio_tail hkl n hx).trans
  apply (div_le_iff₀ hx).mpr
  have h := (le_max_right 1 (1/ε)).trans (hs n hn).le
  exact (div_le_iff₀ hε).mp h |>.trans_eq (mul_comm _ _)

end ANNS.CircleSobolev
