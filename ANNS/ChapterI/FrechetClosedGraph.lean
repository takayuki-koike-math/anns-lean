module

public import ANNS.ChapterI.FrechetOpenMapping

/-! # Closed graphs between Fréchet spaces

The closed graph is complete in the inherited product uniformity. Its first
projection is a continuous linear bijection, so the proved Fréchet open mapping
result supplies the continuity of its inverse. No normability is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.FrechetClosedGraph

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsUniformAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [CompleteSpace F] [FirstCountableTopology F]

theorem continuous_of_graph_closed (g : E →ₗ[ℝ] F) (hg : IsClosed (g.graph : Set (E × F))) :
    Continuous g := by
  let : CompleteSpace g.graph := hg.isComplete.completeSpace_coe
  let : IsUniformAddGroup g.graph := g.graph.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology g.graph :=
    Topology.IsInducing.firstCountableTopology (f := g.graph.subtype) .subtypeVal
  let φ₀ : E →ₗ[ℝ] E × F := LinearMap.id.prod g
  have hleft : LeftInverse Prod.fst φ₀ := fun _ ↦ rfl
  let φ : E ≃ₗ[ℝ] g.graph :=
    (LinearEquiv.ofLeftInverse hleft).trans (LinearEquiv.ofEq _ _ g.graph_eq_range_prod.symm)
  let ψ : g.graph →L[ℝ] E := ⟨φ.symm.toLinearMap,continuous_subtypeVal.fst⟩
  have ho : IsOpenMap φ.symm := FrechetOpen.isOpenMap_frechet ψ φ.symm.surjective
  have hc : Continuous φ := φ.symm.toEquiv.continuous_symm_iff.mpr ho
  exact (continuous_subtypeVal.comp hc).snd

end ANNS.FrechetClosedGraph
