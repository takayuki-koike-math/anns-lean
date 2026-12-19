module

public import ANNS.ChapterIII.QuantitativeRange

/-! # ANNS III.2.107. It suffices to estimate the adjoint on closed test vectors -/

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

omit [CompleteSpace G] in
/-- Projection to the closed kernel leaves the adjoint and the pairing
against closed data unchanged. This avoids imposing any closed-range assumption. -/
theorem restrict_test (hd : Dense (T.domain : Set E)) (hc : D.IsClosed)
    (hs : T.toFun.range ≤ D.ker) (hg : g ∈ D.ker) (v : T.adjoint.domain) :
    ∃ w : T.adjoint.domain, w.val ∈ D.ker ∧ T.adjoint w = T.adjoint v ∧
      ⟪g,w.val⟫_ℂ = ⟪g,v.val⟫_ℂ := by
  let : CompleteSpace D.ker := (isClosed_ker D hc).completeSpace_coe
  obtain ⟨w,hw,z,hz,he⟩ := D.ker.exists_add_mem_mem_orthogonal v.val
  have ht (x : T.domain) : ⟪T.adjoint v,x.val⟫_ℂ = ⟪w,T x⟫_ℂ := by
    rw [LinearPMap.adjoint_isFormalAdjoint hd v x,he,inner_add_left,
      (D.ker.mem_orthogonal' z).mp hz (T x) (hs ⟨x,rfl⟩),add_zero]
  have hm := LinearPMap.mem_adjoint_domain_of_exists (T := T) w ⟨_,ht⟩
  refine ⟨⟨w,hm⟩,hw,LinearPMap.adjoint_apply_eq hd _ ht,?_⟩
  rw [he,inner_add_right,(D.ker.mem_orthogonal z).mp hz _ hg,add_zero]

omit [CompleteSpace G] in
theorem kernel_bound_iff (hd : Dense (T.domain : Set E)) (ht : T.IsClosed) (hc : D.IsClosed)
    (hs : T.toFun.range ≤ D.ker) (hg : g ∈ D.ker) (hC : 0 ≤ C) :
    (∃ x, (x,g) ∈ T.graph ∧ ‖x‖ ≤ C) ↔
    ∀ v : T.adjoint.domain, v.val ∈ D.ker → ‖⟪g,v.val⟫_ℂ‖ ≤ C * ‖T.adjoint v‖ := by
  constructor
  · rintro ⟨x,hx,hn⟩ v _
    exact bound_of_solution hd hx hn v
  · intro hb
    apply range_bound hd ht hC
    intro v
    obtain ⟨w,hw,he,hi⟩ := restrict_test hd hc hs hg v
    rw [← hi,← he]
    exact hb w hw

end ANNS.ChapterIII.L2Existence
