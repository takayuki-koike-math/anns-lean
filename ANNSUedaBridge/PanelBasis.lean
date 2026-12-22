module

public import ANNSUedaBridge.FinitePanels

/-! # ANNS IV.2.27. Choosing refinements from a countable collection on a compact set. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open scoped Manifold ContDiff
open Functions
variable {X : Type} [TopologicalSpace X] {C : Set X}

namespace Panels
variable (D : Panels C)

/-- Countably many choices made on the actual ambient patches. -/
abbrev Key := Σ i : Fin D.size, countableBasis (D.patch i)

def basic (a : D.Key) : Opens X :=
  ⟨Subtype.val '' a.2.val, (D.patch a.1).isOpen.isOpenMap_subtypeVal _
    ((isBasis_countableBasis ↥(D.patch a.1)).isOpen a.2.property)⟩

theorem basic_le (a : D.Key) : D.basic a ≤ D.patch a.1 := by
  rintro x ⟨y,_,rfl⟩
  exact y.property

theorem basic_inside {i : Fin D.size} {x : X} {W : Set X} (h : IsOpen W)
    (hx : x ∈ W) (hi : x ∈ D.patch i) :
    ∃ a : countableBasis (D.patch i), x ∈ D.basic ⟨i,a⟩ ∧ (D.basic ⟨i,a⟩ : Set X) ⊆ W := by
  let q : D.patch i := ⟨x,hi⟩
  have hp : q ∈ Subtype.val ⁻¹' W := hx
  obtain ⟨V,hV,hq,hsub⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open
    hp (h.preimage continuous_subtypeVal)
  exact ⟨⟨V,hV⟩,⟨q,hq,rfl⟩,image_subset_iff.mpr hsub⟩

theorem finite_subfamily (hc : IsCompact C) (P : D.Key → Prop)
    (h : ∀ x ∈ C,∃ a : D.Key, x ∈ D.basic a ∧ P a) :
    ∃ t : Finset D.Key,(∀ a ∈ t,P a) ∧ ∀ x ∈ C,∃ a : t,x ∈ D.basic a.val := by
  classical
  have hall : C ⊆ ⋃ a : {a // P a}, (D.basic a.val : Set X) := by
    intro x hx
    obtain ⟨a,ha,hp⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨a,hp⟩,ha⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun i : {a // P a} => (D.basic i.val : Set X)) (fun i => (D.basic i.val).isOpen) hall
  refine ⟨s.image Subtype.val,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact i.property
  intro x hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨j,hx'⟩ := mem_iUnion.mp ha
  exact ⟨⟨a.val,Finset.mem_image_of_mem _ j⟩,hx'⟩

end Panels

end
end ANNS.ChapterIV.JetTopology
