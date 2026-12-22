module

public import ANNSUedaBridge.HermanVisitEventually

/-! # ANNS III.3.11. A trajectory which catches the Brjuno function stays above it. -/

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
theorem stays_above (h : Irrational θ) (b : IsBrjuno θ)
    (u : phi (alpha θ m) ≤ scan θ x m) (l : m ≤ n) :
    phi (alpha θ n) ≤ scan θ x n := by
  induction n, l using Nat.le_induction with
  | base => exact u
  | succ n _ ih =>
    have a := (cost_le h b n).trans ih
    rw [scan,high h a,← div_eq_inv_mul,le_div_iff₀ (alpha_pos h _),mul_comm]
    rw [phi_succ h b] at ih
    linarith

theorem caught_no_visits (h : Irrational θ) (b : IsBrjuno θ)
    (u : phi (alpha θ m) ≤ scan θ x m) : ¬ Visits θ x := by
  intro p
  obtain ⟨n,l,v⟩ := p m
  exact v.not_ge ((cost_le h b n).trans (stays_above h b u l))
end Herman
end
end ANNS.ChapterIII.Dynamics
