module

public import ANNSUedaBridge.HermanVisitSum

/-! # ANNS III.3.11. Bounded partial sums, convergence and a tail bound with loss four. -/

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
theorem Above.partial_sum (a : Above θ x) (h : Irrational θ) (n : ℕ) :
    (∑ i ∈ Finset.range n, term θ i) ≤ x+4 := by
  have p := mul_nonneg (beta_pos h n).le ((cost_pos h n).le.trans (a n))
  have v := (beta_summable h).sum_le_tsum (Finset.range n) (fun i _ => (beta_pos h i).le)
  exact (le_add_of_nonneg_right p).trans ((a.telescope h n).le.trans
    (add_le_add_right (v.trans (beta_total h)) x))

theorem Above.brjuno (a : Above θ x) (h : Irrational θ) : IsBrjuno θ :=
  of_gauss h (summable_of_sum_range_le (term_nonneg h) (a.partial_sum h))

theorem Above.bound (a : Above θ x) (h : Irrational θ) (n : ℕ) :
    phi (alpha θ n) ≤ scan θ x n + 4 :=
  Real.tsum_le_of_sum_range_le (term_nonneg (irrational h n))
    ((a.tail h n).partial_sum (irrational h n))
end Herman
end
end ANNS.ChapterIII.Dynamics
