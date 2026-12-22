module

public import ANNS.ChapterIII.ExhaustionLevels

/-! # ANNS III.2.185. Shifts and changes on a compact set preserve exhaustiveness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 907000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {U W : Opens X} {Ω C : Set Y} {v : X → ℝ}

theorem lower (h : Exhausts v) (a : Continuous v) :
    ∃ B : ℝ, ∀ x, 5 ≤ v x + B := by
  obtain ⟨u,k⟩ := (closed_levels h a 0).bddBelow_image a.continuousOn
  refine ⟨5 - min u 0,fun x => ?_⟩
  have b : min u 0 ≤ v x := by
    rcases le_total (v x) 0 with t|t
    · exact (min_le_left _ _).trans (k (mem_image_of_mem _ t))
    exact (min_le_right _ _).trans t
  linarith

theorem shifted (h : Exhausts v) (B : ℝ) :
    Exhausts (fun x => v x + B) := by
  intro c
  have t : {x | v x + B < c} = {x | v x < c - B} := by
    ext x
    exact lt_sub_iff_add_lt.symm
  rw [t]
  exact h _

theorem unchanged_outside [T2Space X] {L : Set X} {g : X → ℝ}
    (a : Continuous v) (b : Continuous g) (e : Exhausts v)
    (k : IsCompact L) (s : ∀ x ∉ L, g x = v x) : Exhausts g := by
  apply exhausts_of_le
  intro c
  apply (k.union (closed_levels e a c)).of_isClosed_subset (isClosed_le b continuous_const)
  intro x hx
  exact or_iff_not_imp_left.mpr fun t => (s x t).symm.trans_le (show g x ≤ c from hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
