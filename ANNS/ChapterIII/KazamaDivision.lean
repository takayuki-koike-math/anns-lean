module

public import ANNS.ChapterIII.KazamaMean

/-! # ANNS III.2.198 and 200. Division of positive Taylor modes with a controlled loss of radius -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
open ANNS.AnnularCauchy
variable {f : ℂ → ℂ} {C r R s : ℝ}

def part (u : ℂ) (f : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  (taylorCoeff f n / (u^n-1)) * w^n

def solution (u : ℂ) (f : ℂ → ℂ) (w : ℂ) := ∑' n, part u f n w

def Loss (u : ℂ) (C r : ℝ) := 0 < C ∧ 1 < r ∧
  ∀ n : ℕ, 0 < n → C ≤ delta u n * r^n

theorem loss (d : Bound u) : ∃ C r : ℝ, Loss u C r := bound_iff.mp d

theorem Loss.regular (h : Loss u C r) : Nonresonant u := by
  intro n hn e
  have i := h.2.2 n hn
  rw [delta_eq,e,sub_self,norm_zero,zero_mul] at i
  exact h.1.not_ge i

theorem majorize (h : Loss u C r) (f : ℂ → ℂ) (hz : ‖z‖ < s) (n : ℕ) :
    ‖part u f n z‖ ≤ C⁻¹ * ‖taylorCoeff f n * ((r*s : ℝ) : ℂ)^n‖ := by
  have hc := h.1
  have hr := zero_lt_one.trans h.2.1
  have hs := (norm_nonneg _).trans_lt hz
  by_cases hn : n = 0
  · rw [hn,part,pow_zero,sub_self,div_zero,zero_mul,norm_zero]
    positivity
  have d : 0 < ‖u^n-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h.regular n (Nat.pos_of_ne_zero hn)))
  have b := h.2.2 n (Nat.pos_of_ne_zero hn)
  rw [delta_eq,mul_comm] at b
  rw [part,norm_mul,norm_div,norm_pow,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos hr hs),mul_pow]
  have j := pow_le_pow_left₀ (norm_nonneg z) hz.le n
  calc
    _ = (‖taylorCoeff f n‖ * ‖z‖ ^ n) / ‖u^n-1‖ := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ d]
      calc
        _ ≤ ‖taylorCoeff f n‖ * s ^ n := mul_le_mul_of_nonneg_left j (norm_nonneg _)
        _ = C⁻¹ * (‖taylorCoeff f n‖ * s^n) * C := by field_simp
        _ ≤ C⁻¹ * (‖taylorCoeff f n‖ * s^n) * (r^n * ‖u^n - 1‖) :=
          mul_le_mul_of_nonneg_left b (by positivity)
        _ = _ := by ring

theorem normal (h : Loss u C r) (hf : DifferentiableOn ℂ f (ball 0 R))
    (p : 0 < s) (w : r*s < R) :
    HasSumUniformlyOn (part u f) (solution u f) (ball 0 s) := by
  have hr := zero_lt_one.trans h.2.1
  have m : ((r*s:ℝ):ℂ) ∈ ball (0:ℂ) R := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hr p)]
    exact w
  exact HasSumUniformlyOn.of_norm_le_summable
    ((taylor_sum hf m).summable.norm.mul_left C⁻¹)
    (fun n z hz => majorize h f (mem_ball_zero_iff.mp hz) n)

theorem analytic_solution (h : Loss u C r) (hf : DifferentiableOn ℂ f (ball 0 R))
    (p : 0 < s) (w : r*s < R) : AnalyticOnNhd ℂ (solution u f) (ball 0 s) := by
  have t := (normal h hf p w).hasSumLocallyUniformlyOn.summableLocallyUniformlyOn
  refine (t.differentiableOn isOpen_ball fun n z _ => ?_).analyticOnNhd isOpen_ball
  exact differentiableAt_const _ |>.mul (differentiableAt_id.pow n)

end ANNS.ChapterIII.Kazama

