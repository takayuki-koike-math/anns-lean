module

public import ANNSUedaBridge.HermanVisitBound

/-! # ANNS III.3.11. Failure of the Brjuno sum forces arbitrarily late visits from every initial value. -/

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
def Visits (θ x : ℝ) : Prop := ∀ N : ℕ, ∃ n ≥ N, scan θ x n < cost θ n

theorem of_tail (h : Irrational θ) (b : IsBrjuno (alpha θ n)) : IsBrjuno θ := by
  apply of_gauss h
  apply (summable_nat_add_iff n).mp
  apply ((direct (irrational h n) b).mul_left (beta θ n)).congr
  intro i
  rw [Nat.add_comm i,term_shift h]

theorem no_visits (h : Irrational θ) (p : ¬ Visits θ x) :
    ∃ n, Above (alpha θ n) (scan θ x n) := by
  unfold Visits at p
  push Not at p
  obtain ⟨n,u⟩ := p
  refine ⟨n,fun i => ?_⟩
  rw [cost_shift h,scan_shift h]
  exact u _ (Nat.le_add_right _ _)

theorem not_brjuno_visits (h : Irrational θ) (p : ¬ IsBrjuno θ) (x : ℝ) :
    Visits θ x := by
  by_contra l
  obtain ⟨n,a⟩ := no_visits h l
  exact p (of_tail h (a.brjuno (irrational h n)))
end Herman
end
end ANNS.ChapterIII.Dynamics
