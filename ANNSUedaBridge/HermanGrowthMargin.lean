module

public import ANNSUedaBridge.HermanGrowthAction

/-! # ANNS III.3.11. A uniform allowance for the loss over successive Gauss digits. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}

/-- The factor 1+α absorbs two successive affine losses even when
one of the Gauss iterates is very close to one. -/
def excess (θ D : ℝ) (n : ℕ) : ℝ := 2*D*(1 + alpha θ n)

theorem excess_le (p : 0 ≤ D) (θ : ℝ) (n : ℕ) : excess θ D n ≤ 4*D := by
  unfold excess
  nlinarith [mul_nonneg p (sub_nonneg.mpr (alpha_lt θ n).le)]

theorem excess_ge (h : Irrational θ) (p : 0 ≤ D) (n : ℕ) :
    2*D ≤ excess θ D n :=
  le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (alpha_pos h n).le)

theorem excess_next (h : Irrational θ) (p : 0 ≤ D) (n : ℕ) :
    D + Real.exp (-cost θ n) * excess θ D (n+1) ≤ excess θ D n := by
  rw [cost,Real.exp_neg,Real.exp_log (inv_pos.mpr (alpha_pos h n)),inv_inv]
  unfold excess
  nlinarith only [mul_le_mul_of_nonneg_left (gauss_pair h n) p]

theorem Growth.step (g : Growth C (cost θ n) r s) (a : Allowance C A D)
    (h : Irrational θ) (q : 0 ≤ x) (t : A * x + excess θ D n ≤ r) :
    A * action (cost θ n) x + excess θ D (n+1) ≤ s := by
  obtain ⟨_,b,d⟩ := a.positive
  rcases le_total (cost θ n) (A*x/2 + D/2) with l|l
  · exact g.affine a (cost_pos h n).le q (by linarith [excess_next h d.le n]) l
  · exact g.exponential a q (excess_le d.le _ _) (le_min (by
      nlinarith [excess_ge h d.le n,mul_nonneg (show 0 ≤ A by linarith) q]) l)

end Herman
end
end ANNS.ChapterIII.Dynamics
