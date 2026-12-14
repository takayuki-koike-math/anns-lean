module

public import ANNS.ChapterI.EmbeddedHorizontalGraph

/-! # I.8.68. The leaf of a monodromy fixed point projects diffeomorphically onto the base -/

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

variable (E)

theorem ParallelValues.embedded_graph (w : c.ParallelValues F) : letI := (𝒜).chartedSpace
    ∃ (_ : ChartedSpace E ↥(range w.graph)), IsManifold 𝓘(ℝ,E) ∞ ↥(range w.graph) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞
        (Subtype.val : ↥(range w.graph) → c.TotalSpace (F := F)) ∧
      ∃ d : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ↥(range w.graph) X ∞,∀ z,d z=c.projection z.val := by
  let := (𝒜).chartedSpace
  let e := w.graphHomeomorph
  have hu (x : X) : ∃ (i : ι) (v : F),∀ᶠ z in 𝓝 x,c.projection (e z).val ∈ c.U i ∧
      c.flatChart i (e z).val=(z,v) := by
    obtain ⟨i,hi⟩ := c.cover x
    refine ⟨i,w.val i x,?_⟩
    filter_upwards [(c.isOpen_U i).mem_nhds hi,w.eventually_val i hi] with z hz he
    exact ⟨hz,(w.graph_chart i hz).trans (congrArg (Prod.mk z) he)⟩
  obtain ⟨a,b,h,d,hd⟩ := c.horizontal_graph E hc ha e id
    (Homeomorph.refl X).isLocalHomeomorph Manifold.IsSmoothEmbedding.id hu
  refine ⟨a,b,h,d,fun z ↦ ?_⟩
  rw [hd]
  exact congrArg (fun y ↦ c.projection y.val) (e.apply_symm_apply z)

theorem fixed_horizontal_leaf [FaithfulSMul G F] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {x : X} (i : ι) (hi : x ∈ c.U i) (v : F)
    (hv : ∀ a,c.flatMonodromy (F := F) hc i hi a • v=v) :
    letI := (𝒜).chartedSpace
    ∃ w : c.ParallelValues F,w.val i x=v ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞ w.graph ∧
      (∀ z,c.projection (w.graph z)=z) ∧
      c.horizontal (c.point i v ⟨x,hi⟩)=range w.graph ∧
      ∃ (_ : ChartedSpace E ↥(range w.graph)), IsManifold 𝓘(ℝ,E) ∞ ↥(range w.graph) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞
          (Subtype.val : ↥(range w.graph) → c.TotalSpace (F := F)) ∧
        ∃ d : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ↥(range w.graph) X ∞,∀ z,d z=c.projection z.val := by
  obtain ⟨w,hw⟩ := c.parallelValues_of_fixed hc i hi v hv
  refine ⟨w,hw,w.smooth c E hc ha,w.graph_proj,?_,w.embedded_graph c E hc ha⟩
  have he : w.graph x=c.point i v ⟨x,hi⟩ := (w.graph_eq i hi).trans (by rw [hw])
  rw [← he]
  exact w.graph_leaf x

end ANNS.CousinData.Cocycle
