module

public import ANNSUedaBridge.HermanVisitSchedule

/-! # ANNS III.3.11. A weighted contraction estimate using two consecutive continued-fraction tails. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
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
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
/-- A permitted enlargement in a single inverse step. -/
def shrink (A : ℝ) : ℝ := 5 / 4 / A + 1/100

theorem shrink_pos (l : 1 < A) : 0 < shrink A := by
  have := zero_lt_one.trans l
  unfold shrink
  positivity

theorem shrink_weight (h : Irrational θ) (n : ℕ) :
    shrink (alpha θ n)⁻¹ * (alpha θ (n+1) + 7/10) ≤ 19/20 * (alpha θ n + 7/10) := by
  rw [shrink,div_inv_eq_mul]
  nlinarith only [gauss_pair h n,(alpha_pos h n).le,(alpha_lt θ (n+1)).le]

def ceiling (θ : ℝ) (n k : ℕ) : ℝ :=
  (19/20:ℝ)^(k-n) * (alpha θ n + 7/10)

theorem ceiling_at (h : Irrational θ) (k : ℕ) : 1/2 ≤ ceiling θ k k := by
  rw [ceiling,Nat.sub_self,pow_zero,one_mul]
  linarith [alpha_pos h k]

theorem ceiling_pos (h : Irrational θ) (n k : ℕ) : 0 < ceiling θ n k := by
  have := alpha_pos h n
  unfold ceiling
  positivity

theorem ceiling_small (h : Irrational θ) (n k : ℕ) : ceiling θ n k < 2 := by
  unfold ceiling
  have a : 0 ≤ alpha θ n + 7/10 := by linarith [alpha_pos h n]
  exact lt_of_le_of_lt (mul_le_of_le_one_left a
    (pow_le_one₀ (by norm_num) (by norm_num))) (by linarith [alpha_lt θ n])
end Herman
end
end ANNS.ChapterIII.Dynamics
