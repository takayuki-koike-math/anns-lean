module

public import ANNSUedaBridge.HardyWeights

/-! # ANNS III.3.13. A convolution estimate on each antidiagonal. -/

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

def budget := 4 * ∑' n, square n

theorem budget_nonneg : 0 ≤ budget := mul_nonneg (by norm_num) (tsum_nonneg square_nonneg)

theorem kernel_sum (hs : 0 < s) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (kernel s p.1 p.2)^2 ≤ budget := by
  refine (sum_le_sum fun p _ => kernel_le hs p.1 p.2).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have e : ∑ p ∈ antidiagonal n, square p.2 = ∑ p ∈ antidiagonal n, square p.1 :=
    Finset.Nat.sum_antidiagonal_swap (f:=fun p => square p.1)
  rw [e,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => square i)]
  unfold budget
  linarith [square_summable.sum_le_tsum (range n.succ) (fun i _ => square_nonneg i)]

def convolution (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ antidiagonal n, f p.1 * g p.2

def energy (a b : H) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, ‖a p.1‖^2 * ‖b p.2‖^2

theorem convolve_le (s : ℕ) (a b : H) (n : ℕ) :
    weight s n * ‖convolution (coef s a) (coef s b) n‖ ≤
      ∑ p ∈ antidiagonal n, kernel s p.1 p.2 * (‖a p.1‖ * ‖b p.2‖) := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos s n).le).trans ?_
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun p hp => ?_)
  obtain ⟨i,j⟩ := p
  have h : i+j = n := mem_antidiagonal.mp hp
  subst n
  simp only [norm_mul,kernel]
  rw [← norm_scale s a i,← norm_scale s b j]
  field_simp [(weight_pos s i).ne',(weight_pos s j).ne']

theorem energy_bound (hs : 0 < s) (a b : H) (n : ℕ) :
    (weight s n * ‖convolution (coef s a) (coef s b) n‖)^2 ≤ budget * energy a b n := by
  have t := sum_mul_sq_le_sq_mul_sq (antidiagonal n)
    (fun p => kernel s p.1 p.2) (fun p => ‖a p.1‖ * ‖b p.2‖)
  simp only [mul_pow] at t
  refine ((pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
    (convolve_le s a b n) 2).trans t).trans ?_
  exact mul_le_mul_of_nonneg_right (kernel_sum hs n) (by positivity)

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
