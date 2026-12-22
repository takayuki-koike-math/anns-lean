module

public import ANNSUedaBridge.HermanTails

/-! # ANNS III.3.11. The arithmetic iteration defining Herman's condition. -/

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

/-- One step in the arithmetic test from [Y3]. The argument L is
log(1/α), so above the junction the slope is exactly 1/α. -/
def action (L r : ℝ) := if L ≤ r then Real.exp L * (r-L+1) else Real.exp r

def height (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => action (cost θ k) (height θ k)

def ConditionH (θ : ℝ) : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, phi (alpha θ (m+k)) ≤ height (alpha θ m) k

theorem step (h : Irrational θ) (m k : ℕ) :
    height (alpha θ m) (k+1) = action (cost θ (m+k)) (height (alpha θ m) k) := by
  rw [height,cost,shift h,cost]

theorem high (h : Irrational θ) (l : cost θ n ≤ r) :
    action (cost θ n) r = (alpha θ n)⁻¹ * (r - cost θ n + 1) := by
  rw [action,ite_eq_left l,cost,Real.exp_log (inv_pos.mpr (alpha_pos h n))]

theorem low (l : r ≤ L) : action L r = Real.exp r := by
  rcases l.eq_or_lt with rfl|v
  · simp [action]
  · exact ite_eq_right v.not_ge

theorem gain (l : 0 ≤ L) (r : ℝ) : r + 1 ≤ action L r := by
  unfold action
  split_ifs with t
  · apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp L) (by linarith : 0 ≤ r-L+1))
    nlinarith [mul_nonneg l (sub_nonneg.mpr t)]
  exact Real.add_one_le_exp r

theorem height_ge (h : Irrational θ) (k : ℕ) : (k:ℝ) ≤ height θ k := by
  induction k with
  | zero => simp [height]
  | succ k ih =>
    rw [height,Nat.cast_succ]
    exact (add_le_add_left ih 1).trans (gain (cost_pos h _).le _)

end Herman
end
end ANNS.ChapterIII.Dynamics
