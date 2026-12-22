module

public import ANNS.ChapterI.AnnularLaurent
public import ANNS.ChapterI.FiniteCodimensionClosed
public import Oka.LaurentNegative

/-! # ANNS III.2.198–200. Rotation, its positive and negative multipliers and the exponential bound (233) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}

def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * (2 * Real.pi * Complex.I))

def Nonresonant (u : ℂ) : Prop := ∀ n : ℕ, 0 < n → u ^ n ≠ 1

def delta (u : ℂ) (n : ℕ) : ℝ := ‖1-u^n‖

def Bound (u : ℂ) : Prop :=
  ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ n : ℕ, 0 < n → C * Real.exp (-b * n) ≤ delta u n

theorem phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem regular (h : Irrational θ) : Nonresonant (phase θ) := by
  intro n hn e
  rw [phase,← Complex.exp_natCast_mul,← mul_assoc,Complex.exp_eq_one_iff] at e
  obtain ⟨k,hk⟩ := e
  have p : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have t : (n:ℝ) * θ = (k:ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast] using
      mul_right_cancel₀ p hk
  exact (h.natCast_mul hn.ne').ne_int k t

theorem delta_eq (u : ℂ) (n : ℕ) : delta u n = ‖u^n-1‖ := norm_sub_rev _ _

theorem inverse_delta (hu : ‖u‖ = 1) (n : ℕ) : delta u⁻¹ n = delta u n := by
  have h : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];exact one_ne_zero)
  rw [delta,inv_pow,show 1 - (u^n)⁻¹ = (u^n-1) / u^n by rw [sub_div,div_self (pow_ne_zero n h),one_div]]
  rw [norm_div,norm_pow,hu,one_pow,div_one,delta_eq]

theorem inverse_bound (hu : ‖u‖ = 1) (d : Bound u) : Bound u⁻¹ := by
  obtain ⟨C,b,hc,hb,k⟩ := d
  exact ⟨C,b,hc,hb,fun n hn => (k n hn).trans_eq (inverse_delta hu n).symm⟩

theorem bound_iff : Bound u ↔
    ∃ C r : ℝ, 0 < C ∧ 1 < r ∧ ∀ n : ℕ, 0 < n → C ≤ delta u n * r^n := by
  constructor
  · rintro ⟨C,b,hc,hb,k⟩
    refine ⟨C,Real.exp b,hc,Real.one_lt_exp_iff.mpr hb,fun n hn => ?_⟩
    have t := k n hn
    rw [neg_mul,Real.exp_neg,mul_comm b,Real.exp_natCast_mul,← div_eq_mul_inv] at t
    exact (div_le_iff₀ (by positivity)).mp t
  rintro ⟨C,r,hc,hr,k⟩
  refine ⟨C,Real.log r,hc,Real.log_pos hr,fun n hn => ?_⟩
  have t : 0 < r := zero_lt_one.trans hr
  rw [neg_mul,Real.exp_neg,mul_comm (Real.log r),Real.exp_natCast_mul,
    Real.exp_log t,← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr (k n hn)

end ANNS.ChapterIII.Kazama

