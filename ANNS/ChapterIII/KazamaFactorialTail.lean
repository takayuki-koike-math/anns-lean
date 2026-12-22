module

public import ANNS.ChapterIII.KazamaFactorialScale

/-! # ANNS III.2.202. A lower bound for every denominator, including integral truncations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Factorial

open Set Filter Function Metric ANNS
open scoped Topology Real
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
open LiouvilleNumber
open scoped Nat
variable {k q : ℕ}

theorem tail_lower (k : ℕ) : 1 / denom (k+1) ≤ remainder 10 k := by
  have h := partialSum_add_remainder (by norm_num : (1:ℝ) < 10) k
  have t := partialSum_add_remainder (by norm_num : (1:ℝ) < 10) (k+1)
  rw [partialSum_succ] at t
  have j := remainder_pos (by norm_num : (1:ℝ) < 10) (k+1)
  unfold denom
  linarith

theorem tail_upper (hk : 3 ≤ k) (hp : (q:ℝ) < denom k) :
    q * remainder 10 k ≤ 1 / (2 * denom k) := by
  have hd := denom_large k
  have hd' : 0 < denom k := by linarith
  have h : remainder 10 k ≤ 1 / (denom k) ^ k :=
    (remainder_lt k (by norm_num : (2:ℝ) ≤ 10)).le
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ denom k * (denom k * denom k) := by gcongr
    _ = denom k ^ 3 := by ring
    _ ≤ denom k ^ k := pow_le_pow_right₀ (by linarith) hk

theorem truncation_sep (q k : ℕ) (m : ℤ)
    (h : (q:ℝ) * partialSum 10 k ≠ (m:ℝ)) :
    1 / denom k ≤ |q * partialSum 10 k - m| := by
  obtain ⟨p,e⟩ := partialSum_eq_rat (by decide : (0:ℕ) < 10) k
  push_cast at e
  have a : 0 < denom k := by linarith [denom_large k]
  let b : ℤ := (q:ℤ)*p - m*(10:ℤ)^(k !)
  have t : (q * partialSum 10 k - m) * denom k = (b:ℝ) := by
    rw [e,sub_mul,mul_assoc,div_mul_cancel₀ _ a.ne']
    simp only [b,denom,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  have j : b ≠ 0 := by
    intro v
    rw [v,Int.cast_zero] at t
    exact (mul_ne_zero (sub_ne_zero.mpr h) a.ne') t
  rw [div_le_iff₀ a,← abs_of_pos a,← abs_mul,t]
  exact_mod_cast Int.one_le_abs j

theorem sep_integer (hq : 0 < q) (hk : 3 ≤ k) (hp : (q:ℝ) < denom k) (m : ℤ) :
    1 / (2 * denom (k+1)) ≤ |q * liouvilleNumber 10 - m| := by
  rw [← partialSum_add_remainder (by norm_num : (1:ℝ) < 10) k,mul_add,add_sub_right_comm]
  have hd : 0 < denom k := by linarith [denom_large k]
  have hd' : 0 < denom (k+1) := hd.trans_le (denom_mono k)
  have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q)
    (remainder_pos (by norm_num : (1:ℝ) < 10) k).le
  by_cases e : (q:ℝ)*partialSum 10 k = (m:ℝ)
  · rw [e,sub_self,zero_add,abs_of_nonneg p]
    exact (one_div_le_one_div_of_le hd' (by linarith)).trans
      ((tail_lower k).trans (le_mul_of_one_le_left
        (remainder_pos (by norm_num) k).le (by exact_mod_cast hq)))
  have z := abs_sub_abs_le_abs_sub ((q:ℝ)*partialSum 10 k-m) (-((q:ℝ)*remainder 10 k))
  rw [abs_neg,abs_of_nonneg p,sub_neg_eq_add] at z
  refine (one_div_le_one_div_of_le (mul_pos two_pos hd)
    (mul_le_mul_of_nonneg_left (denom_mono k) two_pos.le)).trans ?_
  have r : 1 / denom k = 1 / (2 * denom k) + 1 / (2 * denom k) := by field_simp;ring
  linarith [truncation_sep q k m e,tail_upper hk hp]

end ANNS.ChapterIII.Kazama.Factorial
