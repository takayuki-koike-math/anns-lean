module

public import ANNSUedaBridge.HermanItinerary

/-! # ANNS III.3.11. Contraction over two consecutive Gauss moves. -/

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
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}

theorem gauss_pair (h : Irrational θ) (n : ℕ) :
    alpha θ n * alpha θ (n+1) ≤ 1/2 := by
  have l : (1:ℤ) ≤ ⌊(alpha θ n)⁻¹⌋ := Int.le_floor.mpr (by simpa using (inv_large θ h n).le)
  have b : (1:ℝ) ≤ ↑⌊(alpha θ n)⁻¹⌋ := by exact_mod_cast l
  have w : 2 * alpha θ (n+1) ≤ (alpha θ n)⁻¹ := by
    have g : (↑⌊(alpha θ n)⁻¹⌋:ℝ) + alpha θ (n+1) = (alpha θ n)⁻¹ := by
      rw [alpha_succ,Int.fract]; ring
    linarith [alpha_lt θ (n+1)]
  have p := mul_le_mul_of_nonneg_left w (alpha_pos h n).le
  rw [mul_inv_cancel₀ (alpha_pos h n).ne'] at p
  linarith

theorem beta_pair (h : Irrational θ) (n : ℕ) :
    beta θ (n+2) ≤ beta θ n * (1/2) := by
  rw [beta_rec h,beta_rec h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (gauss_pair h _) (beta_pos h _).le

theorem geometric_pair (s : Summable u) (z : u 0 ≤ 1) (v : u 1 ≤ 1)
    (l : ∀ n, u (n+2) ≤ u n * t) :
    (1-t) * ∑' i, u i ≤ 2 := by
  have ht := ((summable_nat_add_iff 2).mpr s).tsum_le_tsum l (s.mul_right t)
  rw [tsum_mul_right] at ht
  have e := s.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ,Finset.sum_range_one] at e
  linarith

theorem beta_total (h : Irrational θ) : ∑' n, beta θ n ≤ 4 := by
  have v : beta θ 1 ≤ 1 := by rw [beta_rec h,beta_zero,one_mul]; exact (alpha_lt _ _).le
  linarith [geometric_pair (beta_summable h) (beta_zero θ).le v (beta_pair h)]

end Herman
end
end ANNS.ChapterIII.Dynamics
