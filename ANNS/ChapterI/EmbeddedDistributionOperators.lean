module

public import ANNS.ChapterI.UnboundedOperators

/-! # Maximal operators through an injective continuous distribution embedding

This also handles finite systems of distribution components. The graph is an
actual distribution equation, and its closedness follows from continuity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.EmbeddedOperator

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  [IsTopologicalAddGroup D] [T2Space D]
  (e : X →L[ℂ] D) (P : D →L[ℂ] D)

def graphMap : (X × X) →L[ℂ] D :=
  (P.comp e).comp (ContinuousLinearMap.fst ℂ X X)-e.comp (ContinuousLinearMap.snd ℂ X X)

abbrev graph := (graphMap e P).ker

omit [T2Space D] in
theorem mem_graph (u v : X) : (u,v) ∈ graph e P ↔ P (e u)=e v := by
  simp [graph,graphMap,sub_eq_zero]

def realization : Operator.Map X X := (graph e P).toLinearPMap

omit [T2Space D] in
theorem realization_graph (he : Injective e) : (realization e P).graph=graph e P := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u,v⟩ h hu
  apply he
  have hv := (mem_graph e P u v).mp h
  simpa only [show u=0 from hu,map_zero] using hv.symm

theorem realization_closed (he : Injective e) : (realization e P).IsClosed := by
  change IsClosed ((realization e P).graph : Set (X × X))
  rw [realization_graph e P he]
  exact (graphMap e P).isClosed_ker

omit [T2Space D] in
theorem realization_domain (he : Injective e) (u : X) :
    u ∈ (realization e P).domain ↔ ∃ v : X,P (e u)=e v := by
  rw [LinearPMap.mem_domain_iff,realization_graph e P he]
  exact exists_congr (fun v ↦ mem_graph e P u v)

end ANNS.EmbeddedOperator
