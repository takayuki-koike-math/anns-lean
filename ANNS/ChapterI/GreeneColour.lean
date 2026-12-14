module

public import ANNS.ChapterI.GreeneHull

/-! # Finite nonseparating additions in one colour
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

/-- One colour in the compact cover of Greene–Wu, Lemma 10. -/
structure Colour (M : Type*) [TopologicalSpace M] where
  part : ℕ → Set M
  compact : ∀ i,IsCompact (part i)
  connected : ∀ i,IsConnected (part i)
  separate : ∀ i j,i ≠ j → Disjoint (part i) (part j)
  finite : ∀ K : Set M,IsCompact K → {i | (part i ∩ K).Nonempty}.Finite
  nonseparating : ∀ i,∀ U : Set M,IsOpen U → IsConnected U → part i ⊆ U →
    IsPreconnected (U \ part i)

namespace Colour
variable (C : Colour M)

variable [T2Space M] [LocallyConnectedSpace M]

theorem attach (hk : IsCompact K) (hh : NoHoles K) {i : ℕ} (hi : Disjoint (C.part i) K) :
    NoHoles (K ∪ C.part i) := by
  obtain ⟨x,hx⟩ := (C.connected i).nonempty
  have he : C.part i ⊆ Kᶜ := fun _ h ↦ disjoint_left.mp hi h
  have hc := (C.connected i).2.subset_connectedComponentIn hx he
  have ho := hk.isClosed.isOpen_compl.connectedComponentIn (x := x)
  refine hh.attach (C.compact i) (C.compact i).isClosed (V := connectedComponentIn Kᶜ x)
    (by rwa [ho.interior_eq]) (connectedComponentIn_subset _ _) ?_
  exact C.nonseparating i _ ho ⟨⟨x,hc hx⟩,isPreconnected_connectedComponentIn⟩ hc

theorem attach_many (hk : IsCompact K) (hh : NoHoles K) {I : Set ℕ} (hf : I.Finite)
    (hi : ∀ i ∈ I,Disjoint (C.part i) K) :
    NoHoles (K ∪ ⋃ i ∈ I,C.part i) := by
  induction I,hf using Set.Finite.induction_on with
  | empty => simpa
  | @insert i s hn hs ih =>
    have hh' := ih (fun j hj ↦ hi j (mem_insert_of_mem i hj))
    have hc := hk.union (hs.isCompact_biUnion (fun j _ ↦ C.compact j))
    rw [biUnion_insert,union_comm (C.part i),← union_assoc]
    refine C.attach hc hh' (disjoint_union_right.mpr ⟨hi i (mem_insert _ _),?_⟩)
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx'
    exact disjoint_left.mp (C.separate i j (by rintro rfl; contradiction)) hx hxj

end Colour

end ANNS.GreeneWu
