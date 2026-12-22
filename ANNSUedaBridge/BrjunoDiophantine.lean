module

public import ANNSUedaBridge.BrjunoLogarithm

/-! # ANNS III.3.11. Diophantine angles and algebraic irrationals. -/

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

open Brjuno
variable {θ : ℝ}

/-- Definition I.1.6 implies (255), without using linearization of the quadratic model. -/
theorem isBrjuno_of_diophantine (h : ANNS.ChapterI.Diophantine θ) : IsBrjuno θ := by
  have hi := h.irrational
  obtain ⟨C,hc,τ,ht,b⟩ := h
  rw [isBrjuno_iff]
  have hs : Summable fun n : ℕ => (5 / 6:ℝ)^n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_nonneg_of_le (returns hi).weight_nonneg (weight_bound hi hc ht b)
    ((hs.mul_left 2).mul_left _)

theorem isBrjuno_of_algebraic (h : Irrational θ) (v : IsAlgebraic ℤ θ) : IsBrjuno θ :=
  isBrjuno_of_diophantine (ANNS.ChapterI.diophantine_of_algebraic_irrational h v)


end
end ANNS.ChapterIII.Dynamics
