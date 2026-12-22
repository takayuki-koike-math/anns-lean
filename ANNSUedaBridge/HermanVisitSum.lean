module

public import ANNSUedaBridge.HermanVisitTail

/-! # ANNS III.3.11. Exact telescoping when the affine branch is used throughout. -/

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
theorem Above.cancel (a : Above θ x) (h : Irrational θ) (n : ℕ) :
    term θ n + beta θ (n+1) * scan θ x (n+1) = beta θ n * scan θ x n + beta θ n := by
  rw [scan,high h (a n),beta_rec h,mul_assoc (beta θ n),
    ← mul_assoc (alpha θ n),mul_inv_cancel₀ (alpha_pos h n).ne',one_mul,term]
  unfold cost
  ring

theorem Above.telescope (a : Above θ x) (h : Irrational θ) (n : ℕ) :
    (∑ i ∈ Finset.range n, term θ i) + beta θ n * scan θ x n =
      x + ∑ i ∈ Finset.range n, beta θ i := by
  induction n with
  | zero => simp [scan,beta_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,add_assoc,a.cancel h n,
      ← add_assoc,ih,add_assoc]
end Herman
end
end ANNS.ChapterIII.Dynamics
