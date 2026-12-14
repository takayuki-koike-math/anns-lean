module

public import ANNS.ChapterI.FixedMonodromyCoordinates

/-! # I.8.68. Gluing locally constant coordinates in the original bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)

variable [TopologicalSpace F] [ContinuousSMul G F]

namespace ParallelValues

variable {c} (w : c.ParallelValues F)

def graph (x : X) : c.TotalSpace (F := F) :=
  c.chartLift (c.cover x).choose (⟨x,(c.cover x).choose_spec⟩,w.val (c.cover x).choose x)

theorem graph_proj (x : X) : c.projection (w.graph x)=x := rfl

theorem graph_eq (i : ι) {x : X} (hx : x ∈ c.U i) :
    w.graph x=c.chartLift i (⟨x,hx⟩,w.val i x) := by
  let j := (c.cover x).choose
  have hj : x ∈ c.U j := (c.cover x).choose_spec
  exact (c.gluingMap_eq_iff ⟨j,⟨x,hj⟩,w.val j x⟩ ⟨i,⟨x,hx⟩,w.val i x⟩).mpr
    ⟨rfl,w.change j i x hj hx⟩

theorem graph_chart (i : ι) {x : X} (hx : x ∈ c.U i) :
    c.localTrivialization i (w.graph x)=(x,w.val i x) := by
  rw [w.graph_eq i hx,c.chartLift_transition i i hx hx,c.transition_self i hx,one_smul]

omit [TopologicalSpace F] [ContinuousSMul G F] in
theorem eventually_val (i : ι) {x : X} (hx : x ∈ c.U i) :
    ∀ᶠ y in 𝓝 x,w.val i y=w.val i x := by
  rw [← map_nhds_subtypeVal_eq_nhds hx ((c.isOpen_U i).mem_nhds hx)]
  exact (IsLocallyConstant.iff_eventually_eq _).mp (w.locally i) ⟨x,hx⟩

theorem graph_continuous : Continuous w.graph := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hi⟩ := c.cover x
  have h : ContinuousOn w.graph (c.U i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((c.continuous_chartLift i).comp (continuous_id'.prodMk (w.locally i).continuous)).congr
      (fun y ↦ (w.graph_eq i y.property).symm)
  exact h.continuousAt ((c.isOpen_U i).mem_nhds hi)

theorem graph_embedding : IsEmbedding w.graph :=
  Function.LeftInverse.isEmbedding w.graph_proj c.continuous_projection w.graph_continuous

def graphHomeomorph : X ≃ₜ range w.graph := w.graph_embedding.toHomeomorph

end ParallelValues

end ANNS.CousinData.Cocycle
