module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Separation.Regular

/-! # Gluing compatible ambient germs along a closed subset -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X : Type*} [TopologicalSpace X] [RegularSpace X] [ParacompactSpace X] {Y : Set X}

/-- A representative on the ambient space for locally compatible germs along a closed set.
No regularity is required or claimed for the extension away from the set. -/
theorem glueGerms {B : Type*} [Nonempty B] (hY : IsClosed Y) (f : Y → X → B)
    (h : ∀ i : Y, ∀ᶠ j in 𝓝 i, f i =ᶠ[𝓝 j.val] f j) :
    ∃ g : X → B, ∀ i : Y, g =ᶠ[𝓝 i.val] f i := by
  classical
  have aux (i : Y) : ∃ u : Set X, IsOpen u ∧ i.val ∈ u ∧
      ∀ j : Y, j.val ∈ closure u → f i =ᶠ[𝓝 j.val] f j := by
    have hi : {j : Y | f i =ᶠ[𝓝 j.val] f j} ∈ 𝓝 i := h i
    rw [nhds_subtype_eq_comap] at hi
    obtain ⟨s,hs,hs'⟩ := mem_comap.mp hi
    obtain ⟨t,ht,htc,hts⟩ := exists_mem_nhds_isClosed_subset hs
    exact ⟨interior t,isOpen_interior,mem_interior_iff_mem_nhds.mpr ht,fun j hj ↦
      hs' (show j ∈ Subtype.val ⁻¹' s from hts (closure_minimal interior_subset htc hj))⟩
  choose u uo um hu using aux
  obtain ⟨v,vo,vc,vf,vu⟩ := precise_refinement_set hY u uo
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,um ⟨x,hx⟩⟩)
  let g (x : X) := if h : ∃ i, x ∈ v i then f h.choose x else Classical.arbitrary B
  refine ⟨g,fun j ↦ ?_⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp (vc j.property)
  let bad (i : Y) := {x ∈ v i | f i x ≠ f j x}
  have hbad : j.val ∉ closure (⋃ i,bad i) := by
    rw [(vf.subset (g := bad) (fun _ ↦ sep_subset _ _)).closure_iUnion,mem_iUnion]
    rintro ⟨i,hi⟩
    have hj := closure_mono ((show bad i ⊆ v i from sep_subset _ _).trans (vu i)) hi
    obtain ⟨x,hx,hx'⟩ := mem_closure_iff_nhds.mp hi _ (hu i j hj)
    exact hx'.2 hx
  filter_upwards [(vo k).mem_nhds hk,isClosed_closure.isOpen_compl.mem_nhds hbad] with x hx hx'
  have hv : ∃ i,x ∈ v i := ⟨k,hx⟩
  rw [show g x=f hv.choose x by simp only [g,dite_eq_left hv]]
  by_contra hh
  exact hx' (subset_closure (mem_iUnion.mpr ⟨hv.choose,hv.choose_spec,hh⟩))

end ANNS.Hypersurface
