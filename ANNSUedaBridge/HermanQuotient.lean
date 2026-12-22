module

public import ANNSUedaBridge.HermanPairGain

/-! # ANNS III.3.11. A pairwise geometric lower bound from any starting point. -/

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

def quotient (θ : ℝ) (m k : ℕ) := height (alpha θ m) k / size θ (m+k)

theorem quotient_pos (h : Irrational θ) (m : ℕ) (v : 1 ≤ C) (l : 8*C ≤ (k:ℝ)) :
    0 < quotient θ m k :=
  div_pos ((by linarith : (0:ℝ) < k).trans_le (height_ge (irrational h m) k)) (size_pos h _)

theorem quotient_step (h : Irrational θ) (p : 1 ≤ C) (d : ∀ i, cost θ i ≤ C * size θ i)
    (m : ℕ) (l : 8*C ≤ (k:ℝ)) :
    factor θ (m+k) * quotient θ m k ≤ quotient θ m (k+1) := by
  rw [quotient,quotient,step h,← Nat.add_assoc,size_step h]
  exact ratio_gain p (size_four h _) (cost_pos h _).le (d _) (l.trans (height_ge (irrational h m) _))

theorem quotient_pair (h : Irrational θ) (p : 1 ≤ C) (d : ∀ i, cost θ i ≤ C * size θ i)
    (m : ℕ) (l : 8*C ≤ (k:ℝ)) :
    17/16 * quotient θ m k ≤ quotient θ m (k+2) := by
  have u := quotient_step h p d m (show 8*C ≤ ((k+1:ℕ):ℝ) by push_cast;linarith)
  rw [← Nat.add_assoc] at u
  apply le_trans _ u
  apply (mul_le_mul_of_nonneg_right (factor_pair h (m+k)) (quotient_pos h m p l).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (quotient_step h p d m l) (zero_le_one.trans (factor_one h _))

end Herman
end
end ANNS.ChapterIII.Dynamics
