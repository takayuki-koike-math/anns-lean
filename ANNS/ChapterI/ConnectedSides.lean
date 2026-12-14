module

public import ANNS.ChapterI.TwoComponents
public import Mathlib.Topology.LocallyConstant.Basic

/-! # I.8.56. Propagating a side along a connected hypersurface -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X : Type*} [TopologicalSpace X] {Y : Set X}

/-- Each piece comes up to its center. Neighboring centers therefore give
intersecting pieces, and their components are locally constant along the base. -/
theorem connected_side (hY : IsConnected Y) (W : Y → Set X) (wo : ∀ i, IsOpen (W i))
    (wm : ∀ i : Y, i.val ∈ W i) (P : Set X) (hc : ∀ i, IsConnected (W i ∩ P))
    (hb : ∀ i : Y, i.val ∈ closure (W i ∩ P)) :
    IsConnected ((⋃ i,W i) ∩ P) ∧ Y ⊆ closure ((⋃ i,W i) ∩ P) := by
  let S := (⋃ i,W i) ∩ P
  have sub (i : Y) : W i ∩ P ⊆ S := fun _ hz ↦ ⟨mem_iUnion.mpr ⟨i,hz.1⟩,hz.2⟩
  let x (i : Y) := (hc i).nonempty.some
  have hx (i : Y) : x i ∈ W i ∩ P := (hc i).nonempty.some_mem
  let F (i : Y) := connectedComponentIn S (x i)
  have hf (i : Y) : W i ∩ P ⊆ F i := (hc i).isPreconnected.subset_connectedComponentIn (hx i) (sub i)
  have hl : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro i
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds ((wo i).mem_nhds (wm i))]
      with j hj
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (hb j) _ (wo i) hj
    exact (connectedComponentIn_eq (hf j hz')).trans (connectedComponentIn_eq (hf i ⟨hz,hz'.2⟩)).symm
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hY
  let a := Classical.choice hY.nonempty.to_subtype
  have hS : S=F a := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    rintro z ⟨hz,hz'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [← hl.apply_eq_of_preconnectedSpace i a]
    exact hf i ⟨hi,hz'⟩
  refine ⟨⟨⟨x a,sub a (hx a)⟩,?_⟩,fun y hy ↦ closure_mono (sub ⟨y,hy⟩) (hb ⟨y,hy⟩)⟩
  change IsPreconnected S
  rw [hS]
  exact isPreconnected_connectedComponentIn

end ANNS.Hypersurface
