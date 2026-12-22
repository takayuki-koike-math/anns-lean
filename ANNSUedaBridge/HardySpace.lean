module

public import ANNSUedaBridge.SchwarzianFixed
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! # ANNS III.3.13. Hilbert coordinates for weighted Taylor coefficients. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schwarzian.Space
open Schroeder
abbrev H := lp (fun _ : ℕ => ℂ) 2

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℕ → ℂ}

def weight (s n : ℕ) : ℝ := ((n:ℝ)+1)^s

theorem weight_one (s n : ℕ) : 1 ≤ weight s n := one_le_pow₀ (by simp)
theorem weight_pos (s n : ℕ) : 0 < weight s n := zero_lt_one.trans_le (weight_one _ _)

def coef (s : ℕ) (a : H) (n : ℕ) : ℂ := a n / (weight s n:ℂ)

theorem weight_ne (s n : ℕ) : (weight s n:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (weight_pos s n).ne'

theorem weighted (s : ℕ) (a : H) (n : ℕ) :
    (weight s n:ℂ) * coef s a n = a n :=
  mul_div_cancel₀ _ (weight_ne s n)

theorem norm_scale (s : ℕ) (a : H) (n : ℕ) :
    weight s n * ‖coef s a n‖ = ‖a n‖ := by
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos s n).le]
    using congrArg (fun y : ℂ => ‖y‖) (weighted s a n)

theorem coef_le (s : ℕ) (a : H) (n : ℕ) : ‖coef s a n‖ ≤ ‖a‖ := by
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) (weight_one s n)) ?_
  rw [norm_scale]
  exact lp.norm_apply_le_norm (by norm_num) a n

theorem l2 (a : H) : HasSum (fun n : ℕ => ‖a n‖^2) (‖a‖^2) := by
  simpa using lp.hasSum_norm (p:=2) (by norm_num) a

theorem hardy (s : ℕ) (a : H) : Hardy s (coef s a) := by
  change Summable (fun n : ℕ => (weight s n * ‖coef s a n‖)^2)
  simp only [norm_scale]
  exact (l2 a).summable

theorem mk_mem (h : Hardy s f) : Memℓp (fun n => (weight s n:ℂ) * f n) 2 := by
  apply memℓp_gen
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos _ _).le]
  norm_num
  exact h

def encode (h : Hardy s f) : H := ⟨_,mk_mem h⟩

@[simp] theorem coef_encode (h : Hardy s f) : coef s (encode h) n = f n :=
  mul_div_cancel_left₀ _ (weight_ne s n)

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
