module

public import ANNS.ChapterI.HormanderCriterion
public import ANNS.ChapterI.HilbertComplex

/-! # ANNS III.2.107. The norm-preserving form of Hörmander’s range criterion (10) -/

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

/-- Keep the norm bound in the extension step of I.6.20(iii)–(iv). -/
theorem range_bound (hd : Dense (T.domain : Set E)) (hc : T.IsClosed) (hC : 0 ≤ C)
    (hb : ∀ v : T.adjoint.domain, ‖⟪g,v.val⟫_ℂ‖ ≤ C * ‖T.adjoint v‖) :
    ∃ x, (x,g) ∈ T.graph ∧ ‖x‖ ≤ C := by
  obtain ⟨ℓ,hℓ,hb'⟩ := ChapterI.mini_6_20_iii T g hC hb
  obtain ⟨f,hf,hn⟩ := exists_extension_norm_eq T.adjoint.toFun.range ℓ
  let x := (InnerProductSpace.toDual ℂ E).symm f
  have hx (v : T.adjoint.domain) : ⟪g,v.val⟫_ℂ = ⟪x,T.adjoint v⟫_ℂ := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact ((hf (T.adjoint.toFun.rangeRestrict v)).trans (hℓ v)).symm
  have hm : x ∈ T.adjoint.adjoint.domain :=
    T.adjoint.mem_adjoint_domain_of_exists x ⟨g,hx⟩
  have he : T.adjoint.adjoint ⟨x,hm⟩ = g :=
    LinearPMap.adjoint_apply_eq (adjoint_dense T hd hc) _ hx
  refine ⟨x,?_,?_⟩
  · rw [← adjoint_adjoint T hd hc]
    exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨x,hm⟩,rfl,he⟩
  · exact ((InnerProductSpace.toDual ℂ E).symm.norm_map f).trans_le (hn.trans_le hb')

omit [CompleteSpace F] in
theorem bound_of_solution (hd : Dense (T.domain : Set E)) {x : E}
    (hx : (x,g) ∈ T.graph) (hn : ‖x‖ ≤ C) (v : T.adjoint.domain) :
    ‖⟪g,v.val⟫_ℂ‖ ≤ C * ‖T.adjoint v‖ := by
  obtain ⟨u,hu,hg⟩ := T.mem_graph_iff.mp hx
  change u.val = x at hu
  change T u = g at hg
  rw [← hg,(LinearPMap.adjoint_isFormalAdjoint hd).symm u v,hu]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

end ANNS.ChapterIII.L2Existence
