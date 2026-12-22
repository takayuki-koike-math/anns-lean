module

public import ANNSUedaBridge.HardyDivision

/-! # ANNS III.3.13. Integration restores one derivative in weighted square summability. -/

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

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℕ → ℂ}

def shift (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => f n / ((n:ℂ)+1)

theorem shift_bound (s : ℕ) (a : H) (n : ℕ) :
    weight (s+1) (n+1) * ‖shift (coef s a) (n+1)‖ ≤ 2^(s+1)*‖a n‖ := by
  have h : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using
      (Complex.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity))
  rw [shift,norm_div,h,← norm_scale s a n,weight,weight,Nat.cast_add,Nat.cast_one]
  have t : ((n:ℝ)+1+1)^(s+1) ≤ (2*((n:ℝ)+1))^(s+1) :=
    pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) _
  refine (mul_le_mul_of_nonneg_right t (by positivity)).trans ?_
  rw [mul_pow,pow_succ ((n:ℝ)+1)]
  field_simp
  exact le_rfl

theorem shift_hardy (s : ℕ) (a : H) : Hardy (s+1) (shift (coef s a)) := by
  unfold Hardy
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    ((l2 a).summable.mul_left (((2:ℝ)^(s+1))^2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _)) (shift_bound s a n) _

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
