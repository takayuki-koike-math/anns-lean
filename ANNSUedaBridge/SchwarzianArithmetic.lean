module

public import ANNSUedaBridge.SchwarzianDivision

/-! # ANNS III.3.13. The stronger arithmetic condition and loss of two derivatives. -/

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

namespace Schwarzian
variable {f g h u v : ℂ → ℂ} {x z μ : ℂ} {n : ℕ}

open Schroeder
variable {p q : Schroeder.Series} {a b : ℕ → ℂ} {c : ℝ}

/-- The exponent in the example of Remark III.3.13, with the same constant. -/
structure Gap (μ : ℂ) (c : ℝ) : Prop where
  pos : 0 < c
  lower : ∀ n : ℕ, 0 < n → c / (n:ℝ)^2 ≤ ‖1 - μ^n‖

theorem Gap.no_root (w : Gap μ c) (n : ℕ) (hn : 0 < n) : μ^n ≠ 1 := by
  have hc := w.pos
  intro t
  have y := w.lower n hn
  rw [t,sub_self,norm_zero] at y
  exact (not_lt_of_ge y) (by positivity)

theorem Gap.divisor (w : Gap μ c) (b : ℕ → ℂ) (n : ℕ) :
    ‖divide μ b n‖ ≤ ‖b n‖ * ((n:ℝ)+2)^2 / c := by
  have h := w.lower (n+2) (by omega)
  rw [norm_sub_rev,Nat.cast_add,Nat.cast_ofNat] at h
  have hc := w.pos
  rw [divide,norm_div,div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) hc]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).mp h) (norm_nonneg _)

def Hardy (s : ℕ) (b : ℕ → ℂ) : Prop :=
  Summable (fun n : ℕ => (((n:ℝ)+1)^s * ‖b n‖)^2)

theorem Gap.hardy (w : Gap μ c) (s : ℕ) (h : Hardy (s+2) b) :
    Hardy s (divide μ b) := by
  have hc := w.pos
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => ?_) (Summable.mul_left ((4/c)^2) h)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_left (w.divisor b n) (by positivity : 0 ≤ ((n:ℝ)+1)^s)).trans ?_
  have v : ((n:ℝ)+2)^2 ≤ 4*((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [pow_add]
  calc
    _ ≤ ((n:ℝ)+1)^s * (‖b n‖ * (4*((n:ℝ)+1)^2) / c) := by gcongr
    _ = _ := by ring

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
