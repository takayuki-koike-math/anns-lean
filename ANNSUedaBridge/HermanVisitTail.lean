module

public import ANNSUedaBridge.HermanVisitScan

/-! # ANNS III.3.11. Restarting the recursion at a later continued-fraction tail. -/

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
theorem cost_shift (h : Irrational θ) (m i : ℕ) :
    cost (alpha θ m) i = cost θ (m+i) := by rw [cost,shift h,cost]

theorem scan_shift (h : Irrational θ) (x : ℝ) (m i : ℕ) :
    scan (alpha θ m) (scan θ x m) i = scan θ x (m+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [scan,cost_shift h,ih,← Nat.add_assoc,scan]

theorem scan_later (h : Irrational θ) (x : ℝ) (m n i : ℕ) :
    scan (alpha θ (m+n)) (scan (alpha θ m) x n) i = scan (alpha θ m) x (n+i) := by
  rw [← shift h m n,scan_shift (irrational h m)]

def Above (θ x : ℝ) : Prop := ∀ n, cost θ n ≤ scan θ x n

theorem Above.tail (a : Above θ x) (h : Irrational θ) (n : ℕ) :
    Above (alpha θ n) (scan θ x n) := by
  intro i
  rw [cost_shift h,scan_shift h]
  exact a _
end Herman
end
end ANNS.ChapterIII.Dynamics
