module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.SetTheory.Cardinal.Finite

/-! # I.8.56–58. Counting the actual connected components of a subspace -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.Hypersurface

variable {X : Type*} [TopologicalSpace X] {U P N : Set X}

theorem sameComponent (x y : U) :
    ConnectedComponents.mk x=ConnectedComponents.mk y ↔ y.val ∈ connectedComponentIn U x.val := by
  rw [ConnectedComponents.coe_eq_coe,connectedComponentIn_eq_image x.property]
  constructor
  · intro he
    exact ⟨y,he.symm ▸ (mem_connectedComponent (x := y)),rfl⟩
  · rintro ⟨z,hz,h⟩
    have : z=y := Subtype.ext h
    subst z
    exact connectedComponent_eq hz

theorem connected_of_one (h : Nat.card (ConnectedComponents U)=1) : IsConnected U := by
  obtain ⟨hs,⟨a⟩⟩ := Nat.card_eq_one_iff_unique.mp h
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
  refine isConnected_iff_connectedSpace.mpr (connectedSpace_iff_connectedComponent.mpr ⟨x,?_⟩)
  refine eq_univ_of_forall fun y ↦ ?_
  rw [ConnectedComponents.coe_eq_coe.mp (hs.elim (ConnectedComponents.mk x)
    (ConnectedComponents.mk y))]
  exact mem_connectedComponent

theorem two_of_split (hP : IsConnected P) (hN : IsConnected N) (oP : IsOpen P)
    (oN : IsOpen N) (hd : Disjoint P N) (h : U=P ∪ N) :
    Nat.card (ConnectedComponents U)=2 := by
  obtain ⟨x,hx⟩ := hP.nonempty
  obtain ⟨y,hy⟩ := hN.nonempty
  have p : P ⊆ U := h.symm ▸ subset_union_left
  have n : N ⊆ U := h.symm ▸ subset_union_right
  let a : U := ⟨x,p hx⟩
  let b : U := ⟨y,n hy⟩
  refine Nat.card_eq_two_iff.mpr ⟨ConnectedComponents.mk a,ConnectedComponents.mk b,?_,?_⟩
  · intro he
    have sub : connectedComponentIn U x ⊆ P := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      oP oN hd ((connectedComponentIn_subset U x).trans h.subset) ⟨x,mem_connectedComponentIn (p hx),hx⟩
    exact Set.disjoint_left.mp hd (sub ((sameComponent a b).mp he)) hy
  · refine eq_univ_of_forall fun c ↦ ?_
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
    rcases h.subset z.property with hz|hz
    · exact Or.inl ((sameComponent a z).mpr (hP.isPreconnected.subset_connectedComponentIn hx p hz)).symm
    · exact Or.inr ((sameComponent b z).mpr (hN.isPreconnected.subset_connectedComponentIn hy n hz)).symm

theorem split_of_two (h : Nat.card (ConnectedComponents U)=2) :
    ∃ x ∈ U,∃ y ∈ U, Disjoint (connectedComponentIn U x) (connectedComponentIn U y) ∧
      U=connectedComponentIn U x ∪ connectedComponentIn U y := by
  obtain ⟨a,b,hab,hall⟩ := Nat.card_eq_two_iff.mp h
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
  refine ⟨x,x.property,y,y.property,Set.disjoint_left.mpr ?_,
    Subset.antisymm ?_ (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))⟩
  · intro z hx hy
    let w : U := ⟨z,connectedComponentIn_subset _ _ hx⟩
    exact hab (((sameComponent x w).mpr hx).trans ((sameComponent y w).mpr hy).symm)
  · intro z hz
    let w : U := ⟨z,hz⟩
    have hw : ConnectedComponents.mk w ∈ ({ConnectedComponents.mk x,ConnectedComponents.mk y} :
        Set (ConnectedComponents U)) := hall.symm ▸ mem_univ _
    rcases hw with h'|h'
    · exact Or.inl ((sameComponent x w).mp h'.symm)
    · exact Or.inr ((sameComponent y w).mp (mem_singleton_iff.mp h').symm)

end ANNS.Hypersurface
