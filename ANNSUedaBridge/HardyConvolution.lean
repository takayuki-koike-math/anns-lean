module

public import ANNSUedaBridge.HardyKernel

/-! # ANNS III.3.13. The weighted Cauchy product belongs to the same Hilbert space. -/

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

open Finset

theorem energy_sum (a b : H) : HasSum (energy a b) (‖a‖^2*‖b‖^2) := by
  have x := (l2 a).summable
  have y := (l2 b).summable
  have t := x.mul_of_nonneg y (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  rw [← (l2 a).tsum_eq,← (l2 b).tsum_eq,x.tsum_mul_tsum_eq_tsum_sum_antidiagonal y t]
  exact (summable_sum_mul_antidiagonal_of_summable_mul
    (f:=fun n : ℕ => ‖a n‖^2) (g:=fun n : ℕ => ‖b n‖^2) t).hasSum

theorem closed (hs : 0 < s) (a b : H) :
    Hardy s (convolution (coef s a) (coef s b)) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (energy_bound hs a b)
    ((energy_sum a b).summable.mul_left budget)

def product (hs : 0 < s) (a b : H) : H := encode (closed hs a b)

@[simp] theorem coef_product (hs : 0 < s) (a b : H) (n : ℕ) :
    coef s (product hs a b) n = convolution (coef s a) (coef s b) n :=
  coef_encode (closed hs a b)

theorem product_bound (hs : 0 < s) (a b : H) :
    ‖product hs a b‖ ≤ Real.sqrt budget * ‖a‖ * ‖b‖ := by
  have u : ‖product hs a b‖^2 ≤ budget * (‖a‖^2 * ‖b‖^2) := by
    refine hasSum_le (fun n => ?_) (l2 _) ((energy_sum a b).mul_left budget)
    rw [← norm_scale s _ n,coef_product]
    exact energy_bound hs a b n
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt budget_nonneg,mul_assoc]
  exact u

theorem product_eval (hs : 0 < s) (a b : H) (hz : ‖z‖ < 1) :
    realize s (product hs a b) z = realize s a z * realize s b z := by
  have h := eval_norm s a hz
  have t := eval_norm s b hz
  rw [eval_sum,eval_sum,eval_sum,
    h.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal t.of_norm
      (summable_mul_of_summable_norm h t)]
  apply tsum_congr
  intro n
  rw [coef_product,convolution,sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp,pow_add]
  ring

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
