module

public import ANNSUedaBridge.HermanRatio

/-! # ANNS III.3.11. Every pair of consecutive steps brings a fixed relative gain. -/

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
open ANNS.ChapterI
variable {v : ℕ → ℝ}

theorem cost_pair (h : Irrational θ) (i : ℕ) :
    1/2 ≤ cost θ i + cost θ (i+1) := by
  have p := alpha_pos h i
  have t := alpha_pos h (i+1)
  have a := Real.log_le_sub_one_of_pos (mul_pos p t)
  rw [Real.log_mul p.ne' t.ne'] at a
  rw [cost,cost,Real.log_inv,Real.log_inv]
  linarith [gauss_pair h i]

def factor (θ : ℝ) (i : ℕ) := 1 + min (cost θ i) 1/8

theorem factor_one (h : Irrational θ) (i : ℕ) : 1 ≤ factor θ i :=
  le_add_of_nonneg_right (div_nonneg (le_min (cost_pos h _).le zero_le_one) (by norm_num))

theorem factor_pair (h : Irrational θ) (i : ℕ) :
    17/16 ≤ factor θ (i+1) * factor θ i := by
  have v : 1/2 ≤ min (cost θ i) 1 + min (cost θ (i+1)) 1 := by
    rcases min_choice (cost θ i) 1 with l|l <;>
      rcases min_choice (cost θ (i+1)) 1 with e|e <;> rw [l,e] <;>
        linarith [cost_pos h i,cost_pos h (i+1),cost_pair h i]
  have a : 17/16 ≤ factor θ (i+1) + factor θ i - 1 := by unfold factor;linarith
  linarith only [a,mul_nonneg (sub_nonneg.mpr (factor_one h (i+1))) (sub_nonneg.mpr (factor_one h i))]

end Herman
end
end ANNS.ChapterIII.Dynamics
