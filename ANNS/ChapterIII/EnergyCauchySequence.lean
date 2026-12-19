module

public import ANNS.ChapterIII.LeastNormSolution

/-! # ANNS III.2.113. Energy increments and least norm solutions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace ANNS.ChapterIII.L2Existence

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

open Operator

omit [CompleteSpace F] in
theorem least_orthogonal {T : Operator.Map E F} (ht : T.IsClosed) {C : ℝ} {u : F}
    (hs : ∃ x,(x,u) ∈ T.graph ∧ ‖x‖ ^ 2 ≤ C) :
    ∃ x,(x,u) ∈ T.graph ∧ x ∈ T.kerᗮ ∧ ‖x‖ ^ 2 ≤ C := by
  obtain ⟨v,hv,hc⟩ := hs
  let : CompleteSpace T.ker := (isClosed_ker T ht).completeSpace_coe
  obtain ⟨w,hw,x,hx,he⟩ := T.ker.exists_add_mem_mem_orthogonal v
  have hh : (x,u) ∈ T.graph := by
    have hm := T.graph.sub_mem hv (graph_zero.mpr hw)
    rwa [Prod.mk_sub_mk,sub_zero,he,add_sub_cancel_left] at hm
  refine ⟨x,hh,hx,?_⟩
  rw [pythagoras hh hv hx] at hc
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hc

theorem energy_limit {X : Type*} [MetricSpace X] [CompleteSpace X] {f : ℕ → X}
    {a : ℕ → ℝ} {C : ℝ} (hb : ∀ i,a i ≤ C)
    (hd : ∀ i j,i ≤ j → dist (f j) (f i) ^ 2 ≤ a j - a i) :
    ∃ x,Tendsto f atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have h : BddAbove (range a) := ⟨C,forall_mem_range.mpr hb⟩
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup (f := a) (sub_lt_self _ (sq_pos_of_pos hε))
  refine ⟨i, fun j hij ↦ ?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hd i j hij).trans_lt (by linarith [le_ciSup h j]))

end ANNS.ChapterIII.L2Existence
