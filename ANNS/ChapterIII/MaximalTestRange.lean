module

public import ANNS.ChapterIII.MaximalGraphFacts

/-! # ANNS III.2.111. A norm-preserving range test without completeness of the underlying manifold -/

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


open GraphCore
variable {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]

variable (P : Pair V W E F)

open Operator

theorem adjoint_test_closure (hj : DenseRange P.j) (hk : DenseRange P.k) :
    P.maximal.adjoint.graph ≤
      (P.k.prod (P.j.comp P.b)).range.topologicalClosure := by
  let S := (P.k.prod (P.j.comp P.b)).range
  have he : P.maximal.graph = S.adjoint := by
    ext ⟨u,v⟩
    exact (P.maximal_graph hk u v).trans (P.weakGraph_iff u v).symm
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (P.maximal_dense hj hk),he]
  have h := graph_adjoint_antitone (graph_adjoint_antitone S.le_topologicalClosure)
  rwa [graph_adjoint_adjoint S.topologicalClosure S.isClosed_topologicalClosure] at h

/-- The test is on the whole adjoint test space. No assertion of joint
graph density in the maximal domains is needed on the incomplete metric. -/
theorem maximal_test_range (hj : DenseRange P.j) (hk : DenseRange P.k)
    (hC : 0 ≤ C) (hb : ∀ w, ‖⟪P.k w,g⟫_ℂ‖ ^ 2 ≤ C * ‖P.j (P.b w)‖ ^ 2) :
    ∃ x,(x,g) ∈ P.maximal.graph ∧ ‖x‖ ^ 2 ≤ C := by
  have h (v : P.maximal.adjoint.domain) :
      ‖⟪g,v.val⟫_ℂ‖ ≤ Real.sqrt C * ‖P.maximal.adjoint v‖ := by
    have hv : (v.val,P.maximal.adjoint v) ∈ P.maximal.adjoint.graph :=
      P.maximal.adjoint.mem_graph_iff.mpr ⟨v,rfl,rfl⟩
    let S := (P.k.prod (P.j.comp P.b)).range
    have he : closure (S : Set (F × E)) ⊆
        {z : F × E | ‖⟪z.1,g⟫_ℂ‖ ^ 2 ≤ C * ‖z.2‖ ^ 2} := by
      apply closure_minimal
      · rintro _ ⟨w,rfl⟩
        exact hb w
      exact isClosed_le ((continuous_fst.inner continuous_const).norm.pow 2)
        (continuous_const.mul (continuous_snd.norm.pow 2))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hC,norm_inner_symm]
    exact he (adjoint_test_closure P hj hk hv)
  obtain ⟨x,hx,hn⟩ := range_bound (P.maximal_dense hj hk) (maximal_closed P hk)
    (Real.sqrt_nonneg C) h
  exact ⟨x,hx,(pow_le_pow_left₀ (norm_nonneg x) hn 2).trans_eq (Real.sq_sqrt hC)⟩

end ANNS.ChapterIII.L2Existence
