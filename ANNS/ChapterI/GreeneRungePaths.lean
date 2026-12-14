module

public import ANNS.ChapterI.GreeneFilling

/-! # Keeping paths to the exterior while thickening a set without holes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu

variable {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {K L U : Set M} {p : M}

omit [T2Space M] in
theorem NoHoles.component_noncompact (hh : NoHoles K) (hk : IsClosed K) (hp : p ∉ K) :
    ¬ IsCompact (closure (connectedComponentIn Kᶜ p)) := by
  let V := connectedComponentIn Kᶜ p
  have hx : p ∈ V := mem_connectedComponentIn hp
  have hv : IsOpen V := hk.isOpen_compl.connectedComponentIn
  intro h
  apply notMem_empty p
  rw [← hh V hv (connectedComponentIn_subset _ _) _ h]
  · exact hx
  intro q hq
  by_cases hq' : q ∈ K
  · exact Or.inr hq'
  left
  have hm : q ∈ connectedComponentIn Kᶜ q := mem_connectedComponentIn hq'
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hq _
    (hk.isOpen_compl.connectedComponentIn.mem_nhds hm)
  change q ∈ connectedComponentIn Kᶜ p
  rw [connectedComponentIn_eq hz',← connectedComponentIn_eq hz]
  exact hm

theorem NoHoles.escape (hh : NoHoles K) (hk : IsClosed K) (hp : p ∉ K) (hl : IsCompact L) :
    ∃ S : Set M,IsCompact S ∧ IsPreconnected S ∧ p ∈ S ∧ S ⊆ Kᶜ ∧ ¬ S ⊆ L := by
  let V := connectedComponentIn Kᶜ p
  have hx : p ∈ V := mem_connectedComponentIn hp
  have hv : IsOpen V := hk.isOpen_compl.connectedComponentIn
  have ht : ¬ V ⊆ L := fun h ↦ hh.component_noncompact hk hp
    (hl.of_isClosed_subset isClosed_closure (closure_minimal h hl.isClosed))
  obtain ⟨q,hq,hq'⟩ := not_subset.mp ht
  have hc : IsConnected V := ⟨⟨_,hx⟩,isPreconnected_connectedComponentIn⟩
  have hj := (hv.isConnected_iff_isPathConnected.mp hc).joinedIn _ hx _ hq
  refine ⟨range hj.somePath,isCompact_range hj.somePath.continuous,
    isPreconnected_range hj.somePath.continuous,⟨0,hj.somePath.source⟩,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact connectedComponentIn_subset _ _ (hj.somePath_mem t)
  · exact fun hs ↦ hq' (hs ⟨1,hj.somePath.target⟩)

end ANNS.GreeneWu
