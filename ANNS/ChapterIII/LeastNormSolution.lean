module

public import ANNS.ChapterIII.QuantitativeRange

/-! # ANNS III.2.108. The unique least-norm solution by orthogonal projection -/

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
    {T : Operator.Map E F} {D : Operator.Map F G} {g : F} {C c : ℝ}


open Operator

omit [CompleteSpace E] [CompleteSpace F] in
theorem graph_zero {x : E} :
    (x,0) ∈ T.graph ↔ x ∈ T.ker := by
  rw [T.mem_graph_iff,LinearPMap.mem_ker_iff]
  exact ⟨fun ⟨y,hy,ht⟩ ↦ ⟨y,hy.symm,ht⟩,fun ⟨y,hy,ht⟩ ↦ ⟨y,hy.symm,ht⟩⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem pythagoras {x y : E} (hx : (x,g) ∈ T.graph) (hy : (y,g) ∈ T.graph)
    (ho : x ∈ T.kerᗮ) : ‖y‖ ^ 2 = ‖x‖ ^ 2 + ‖y-x‖ ^ 2 := by
  have hk : y-x ∈ T.ker := graph_zero.mp (by
    simpa only [Prod.mk_sub_mk,sub_self] using T.graph.sub_mem hy hx)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (y-x)
    ((T.ker.mem_orthogonal' _).mp ho _ hk)
  simpa only [add_sub_cancel,pow_two] using he

omit [CompleteSpace F] in
theorem project_solution (ht : T.IsClosed) {u : E} (hu : (u,g) ∈ T.graph) :
    ∃! x : E, (x,g) ∈ T.graph ∧ ‖x‖ ≤ ‖u‖ ∧
      ∀ y : E,(y,g) ∈ T.graph → ‖x‖ ≤ ‖y‖ := by
  let : CompleteSpace T.ker := (isClosed_ker T ht).completeSpace_coe
  obtain ⟨v,hv,x,hx,he⟩ := T.ker.exists_add_mem_mem_orthogonal u
  have hs : (x,g) ∈ T.graph := by
    have h := T.graph.sub_mem hu (graph_zero.mpr hv)
    rwa [Prod.mk_sub_mk,sub_zero,he,add_sub_cancel_left] at h
  have hm (y : E) (hy : (y,g) ∈ T.graph) : ‖x‖ ≤ ‖y‖ :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (pythagoras hs hy hx).symm) (norm_nonneg _)
  refine ⟨x,⟨hs,hm u hu,hm⟩,?_⟩
  rintro y ⟨hy,_,hmin⟩
  have hn := le_antisymm (hmin x hs) (hm y hy)
  have h := pythagoras hs hy hx
  rw [hn] at h
  have hz : ‖y-x‖ = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end ANNS.ChapterIII.L2Existence
