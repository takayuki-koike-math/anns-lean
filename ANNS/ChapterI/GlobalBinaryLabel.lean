module

public import ANNS.ChapterI.BinaryTransitionGerms

/-! # I.8.58. Gluing side labels on a simply connected ambient space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X : Type*} [TopologicalSpace X] {Y : Set X}

local instance : TopologicalSpace Flip := ⊥
local instance : DiscreteTopology Flip := ⟨rfl⟩

theorem LabelCover.global [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (A : LabelCover Y) : ∃ g : X → Bool, ∀ i, ∃ σ : Flip, Matches Y g (A.label i) i σ := by
  obtain ⟨ψ,hψ,hc⟩ := A.cocycle.discrete_trivializing_gauge
  let g (z : X) := ψ z z (A.label z z)
  refine ⟨g,fun i ↦ ⟨ψ i i,?_⟩⟩
  have hloc : ∀ᶠ z in 𝓝 i, ψ i z=ψ i i := by
    rw [← map_nhds_subtypeVal_eq_nhds (A.mem i) ((A.openU i).mem_nhds (A.mem i))]
    exact (IsLocallyConstant.iff_eventually_eq _).mp (hψ i) ⟨i,A.mem i⟩
  filter_upwards [hloc,(A.openU i).mem_nhds (A.mem i)] with z hz hzi hn
  have h : ψ z z*A.change z i z=ψ i z :=
    mul_inv_eq_one.mp (hc z i z (A.mem z) hzi)
  have h' := (A.change_matches z i z (A.mem z) hzi).self_of_nhds hn
  unfold g
  rw [h',← hz,← h]
  rfl

end ANNS.Hypersurface
