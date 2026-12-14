module

public import ANNS.ChapterI.GreeneHull

/-! # Every bounded complementary component leaving a compact neighbourhood meets its boundary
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
open Module

variable {M : Type*} [TopologicalSpace M] {K L : Set M}
variable [T2Space M] [LocallyConnectedSpace M] [PreconnectedSpace M] [NoncompactSpace M]

omit [T2Space M] [PreconnectedSpace M] [NoncompactSpace M] in
theorem component_frontier (hk : IsClosed K) (x : M) :
    closure (connectedComponentIn Kᶜ x) ⊆ connectedComponentIn Kᶜ x ∪ K := by
  intro y hy
  by_cases h : y ∈ K
  · exact Or.inr h
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hy _ hk.isOpen_compl.connectedComponentIn
    (mem_connectedComponentIn (show y ∈ Kᶜ from h))
  left
  rw [connectedComponentIn_eq hz',← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn h

omit [T2Space M] in
theorem component_crosses (hk : IsClosed K) (hl : IsClosed L) (hh : K ⊆ interior L)
    {x : M} (hx : x ∉ L) (hc : IsCompact (closure (connectedComponentIn Kᶜ x))) :
    ∃ y ∈ L \ interior L,y ∈ connectedComponentIn Kᶜ x := by
  by_contra! hn
  let W := connectedComponentIn Kᶜ x ∩ Lᶜ
  have ho : IsOpen W := hk.isOpen_compl.connectedComponentIn.inter hl.isOpen_compl
  have hw : closure W ⊆ W := by
    intro y hy
    obtain ⟨hy₁,hy₂⟩ := closure_inter_subset_inter_closure _ _ hy
    rw [closure_compl] at hy₂
    have ha : y ∈ connectedComponentIn Kᶜ x :=
      (component_frontier hk x hy₁).resolve_right (fun h ↦ hy₂ (hh h))
    exact ⟨ha,fun h ↦ hn y ⟨h,hy₂⟩ ha⟩
  have hW : W = ∅ := noHoles_empty W ho (by simp)
    (hw.trans subset_union_left) (hc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))
  have hx' : x ∈ W := ⟨mem_connectedComponentIn (fun h ↦ hx (interior_subset (hh h))),hx⟩
  exact hW.subset hx'

end ANNS.GreeneWu
