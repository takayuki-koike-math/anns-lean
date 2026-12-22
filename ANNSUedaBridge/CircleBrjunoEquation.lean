module

public import ANNSUedaBridge.CircleBrjunoReality

/-! # ANNS III.3.11. Exact solution for nonzero frequencies in the finite block. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}


theorem Stage.solve_one (s : Stage θ k q d) (F : ℂ → ℂ) (z : ℂ) (hl : l ∈ block q) :
    response F θ l (z+θ) - response F θ l z =
      modeAt F l z - (if l = 0 then coeff F 0 else 0) := by
  by_cases hn : l = 0
  · simp [response,modeAt,hn,wv_zero]
  have p : 0 < q := zero_lt_one.trans_le s.one
  have h : wv l θ - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (s.gap_lower hl hn))
  rw [ite_eq_right hn,sub_zero,response,response,modeAt,modeAt,wv_add,← sub_div,div_eq_iff h]
  ring

theorem Stage.solve (s : Stage θ k q d) (F : ℂ → ℂ) (z : ℂ) :
    correction F θ q (z+θ) - correction F θ q z = truncate F q z - coeff F 0 := by
  rw [correction,correction,← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl (fun l hl => s.solve_one F z hl)).trans ?_
  simp [Finset.sum_sub_distrib,s.block_zero,truncate]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
