module

public import ANNSUedaBridge.HermanVisitGap

/-! # ANNS III.3.11. The same arithmetic recursion with an arbitrary starting height. -/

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
def scan (θ x : ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => action (cost θ k) (scan θ x k)

theorem scan_zero (θ : ℝ) (n : ℕ) : scan θ 0 n = height θ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan,height,ih]

theorem scan_gain (h : Irrational θ) (x : ℝ) (n : ℕ) : x+n ≤ scan θ x n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Nat.cast_succ,← add_assoc]
    exact (add_le_add_left ih _).trans (gain (cost_pos h _).le _)

theorem scan_start (h : Irrational θ) (x : ℝ) (n : ℕ) : x ≤ scan θ x n :=
  (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans (scan_gain h _ _)

theorem scan_gap (h : Irrational θ) (p : 0 ≤ x) (l : x ≤ y) (n : ℕ) :
    y-x ≤ scan θ y n - scan θ x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [scan,scan]
    exact ih.trans (action_gap (cost_pos h _).le (p.trans (scan_start h _ _))
      (sub_nonneg.mp ((sub_nonneg.mpr l).trans ih)))
end Herman
end
end ANNS.ChapterIII.Dynamics
