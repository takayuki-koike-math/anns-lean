module

public import ANNS.ChapterI.HorizontalLeafComponent
public import ANNS.ChapterI.HorizontalImmersion

/-! # I.8.68. All horizontal leaves are connected injectively immersed manifolds -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)
variable [TopologicalSpace F] [ContinuousSMul G F]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H F]
    [IsManifold 𝓘(ℝ,H) ∞ F] (hc : c.IsFlat) (ha : ∀ g : G, ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (fun v : F ↦ g • v))

attribute [local instance] flatProductCharted flatProductSmooth
local notation "𝒜" => c.smoothPresentation E hc ha

open SmoothModels

variable (E)

def leafInclusion (d : c.DiscreteTotalSpace (F := F) hc) (z : connectedComponent d) :=
  c.forgetDiscrete hc z.val

theorem immersed_leaf [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (d : c.DiscreteTotalSpace (F := F) hc) :
    letI := (𝒜).chartedSpace
    range (c.leafInclusion hc d)=c.horizontal (c.forgetDiscrete hc d) ∧
    Injective (c.leafInclusion hc d) ∧ ConnectedSpace (connectedComponent d) ∧
    ∃ (_ : ChartedSpace E (connectedComponent d)), IsManifold 𝓘(ℝ,E) ∞ (connectedComponent d) ∧
      Manifold.IsImmersion 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞ (c.leafInclusion hc d) := by
  let := (𝒜).chartedSpace
  obtain ⟨hp,_,hconn⟩ := c.discrete_component_covering hc d
  have hg : ∀ y : connectedComponent d,∃ i v,∀ᶠ z in 𝓝 y,c.projection (c.leafInclusion hc d z) ∈ c.U i ∧
      c.flatChart i (c.leafInclusion hc d z)=((c.discrete hc).projection z.val,v) := by
    intro y
    obtain ⟨i,v,hv⟩ := c.leaf_chart_germ hc y.val
    exact ⟨i,v,continuous_subtypeVal.continuousAt.eventually hv⟩
  refine ⟨?_,(c.forgetDiscrete hc).injective.comp Subtype.val_injective,hconn,
    (overBase E hp.isLocalHomeomorph).chartedSpace,(overBase E hp.isLocalHomeomorph).isManifold,
    c.horizontal_immersion E hc ha hp.isLocalHomeomorph (c.leafInclusion hc d) hg⟩
  rw [c.horizontal_eq_component hc]
  ext z
  exact ⟨fun ⟨u,h⟩ ↦ ⟨u.val,u.property,h⟩,fun ⟨u,hu,h⟩ ↦ ⟨⟨u,hu⟩,h⟩⟩

end ANNS.CousinData.Cocycle
