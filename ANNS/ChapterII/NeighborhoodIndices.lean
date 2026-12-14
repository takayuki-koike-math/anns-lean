module

public import ANNS.ChapterII.DirectedIndices
public import Mathlib.Topology.Sets.Opens

/-! # ANNS II.3.20: the actual open-neighborhood directed system

The order is reverse inclusion. Intersection is a common upper bound and a
fundamental system is exactly a cofinal subset of this original ordered type.
-/

@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace

namespace ANNS.ChapterII

variable {X : Type*} [TopologicalSpace X] (S : Set X)

abbrev NeighborhoodIndex := OrderDual {U : Opens X // S ⊆ (U : Set X)}

instance neighborhoodIndex_nonempty : Nonempty (NeighborhoodIndex S) :=
  ⟨⟨⊤, Set.subset_univ S⟩⟩

def neighborhoodIntersection (U V : NeighborhoodIndex S) : NeighborhoodIndex S :=
  ⟨U.val ⊓ V.val, fun _ hx ↦ ⟨U.property hx, V.property hx⟩⟩

theorem neighborhood_le_iff (U V : NeighborhoodIndex S) :
    U ≤ V ↔ (V.val : Set X) ⊆ U.val := Iff.rfl

theorem neighborhood_le_intersection_left (U V : NeighborhoodIndex S) :
    U ≤ neighborhoodIntersection S U V := by
  change U.val ⊓ V.val ≤ U.val
  exact inf_le_left

theorem neighborhood_le_intersection_right (U V : NeighborhoodIndex S) :
    V ≤ neighborhoodIntersection S U V := by
  change U.val ⊓ V.val ≤ V.val
  exact inf_le_right

instance neighborhoodIndex_directed : IsDirectedOrder (NeighborhoodIndex S) :=
  ⟨fun U V ↦ ⟨neighborhoodIntersection S U V,
    neighborhood_le_intersection_left S U V, neighborhood_le_intersection_right S U V⟩⟩

theorem example_3_20 : DirectedIndex (NeighborhoodIndex S) := ⟨inferInstance, inferInstance⟩

theorem neighborhood_morphism_iff (U V : NeighborhoodIndex S) :
    Nonempty (U ⟶ V) ↔ (V.val : Set X) ⊆ U.val := by
  constructor
  · rintro ⟨f⟩
    exact leOfHom f
  · intro h
    exact ⟨homOfLE h⟩

theorem neighborhood_morphism_unique (U V : NeighborhoodIndex S) (f g : U ⟶ V) :
    f = g := Subsingleton.elim _ _

def FundamentalNeighborhoodSystem (B : Set (NeighborhoodIndex S)) : Prop :=
  ∀ U : NeighborhoodIndex S, ∃ V ∈ B, S ⊆ (V.val : Set X) ∧ (V.val : Set X) ⊆ U.val

theorem fundamentalNeighborhoodSystem_iff_cofinal (B : Set (NeighborhoodIndex S)) :
    FundamentalNeighborhoodSystem S B ↔ CofinalIndices (NeighborhoodIndex S) B := by
  constructor
  · intro h U
    obtain ⟨V, hVB, _, hVU⟩ := h U
    exact ⟨V, hVB, hVU⟩
  · intro h U
    obtain ⟨V, hVB, hVU⟩ := h U
    exact ⟨V, hVB, V.property, hVU⟩

theorem fundamentalNeighborhoodSystem_directed (B : Set (NeighborhoodIndex S))
    (hB : FundamentalNeighborhoodSystem S B) : DirectedIndex B :=
  directed_cofinal_subset (NeighborhoodIndex S) B
    ((fundamentalNeighborhoodSystem_iff_cofinal S B).mp hB)

end ANNS.ChapterII
