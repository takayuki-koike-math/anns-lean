module

public import ANNS.ChapterIII.PrismOrbit
public import ANNS.ChapterIII.FiniteProductCells

/-! # Relabeling finite powers, including repeated entries and fixed points -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


variable {J L : Type} {Y : Type} [TopologicalSpace Y] {G : Subgroup (Equiv.Perm J)}
    {q : (J → X) → Y} {A : L → Set X}

structure PowerOrbit (G : Subgroup (Equiv.Perm J)) (q : (J → X) → Y) : Prop where
  quotient : IsQuotientMap q
  orbit : ∀ x y, q x = q y ↔ ∃ π ∈ G, x ∘ π = y

namespace PowerOrbit

variable (h : PowerOrbit G q)
include h

theorem saturation (B : Set (J → X)) :
    q ⁻¹' (q '' B) = ⋃ π : G, (fun x => x ∘ π.val) ⁻¹' B := by
  ext x
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨π,hπ,rfl⟩ := (h.orbit _ _).mp e.symm
    exact mem_iUnion.mpr ⟨⟨π,hπ⟩,hy⟩
  intro hx
  obtain ⟨π,hπ⟩ := mem_iUnion.mp hx
  exact ⟨_,hπ,((h.orbit _ _).mpr ⟨_,π.property,rfl⟩).symm⟩

theorem open_map : IsOpenMap q := by
  intro B hb
  apply h.quotient.isCoinducing.isOpen_preimage.mp
  rw [h.saturation]
  exact isOpen_iUnion fun π => hb.preimage (continuous_pi fun _ => continuous_apply _)

variable [Finite J]

theorem proper : IsProperMap q := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨h.quotient.continuous,?_,?_⟩
  · intro B hb
    apply h.quotient.isCoinducing.isClosed_preimage.mp
    rw [h.saturation]
    exact isClosed_iUnion_of_finite fun π => hb.preimage (continuous_pi fun _ => continuous_apply _)
  intro y
  obtain ⟨x,rfl⟩ := h.quotient.surjective y
  apply Set.Finite.isCompact
  refine (finite_range (fun π : G => x ∘ π.val)).subset ?_
  intro z hz
  obtain ⟨π,hπ,e⟩ := (h.orbit x z).mp (show q z = q x from hz).symm
  exact ⟨⟨π,hπ⟩,e⟩

theorem weak_local [WeaklyLocallyCompactSpace X] : WeaklyLocallyCompactSpace Y := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := h.quotient.surjective y
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  exact ⟨_,hK.image h.quotient.continuous,h.open_map.image_mem_nhds hx⟩

variable [T2Space X] [T2Space Y] [WeaklyLocallyCompactSpace X]

theorem cells {T : Triangulation X ι} (ha : ∀ l, OnFaces T (A l)) :
    ∃ κ : Type, ∃ V : Triangulation Y κ,
      ∀ B : Set Y, CoordinateLocus A (q ⁻¹' B) → OnFaces V B := by
  have hp := h.proper
  have ho := h.quotient.surjective
  rcases isEmpty_or_nonempty J with hJ|hJ
  · have : Subsingleton Y := ho.subsingleton
    obtain ⟨κ,⟨V⟩⟩ := singleton_space Y
    refine ⟨κ,V,?_⟩
    intro B hb
    exact ⟨(h.quotient.isCoinducing.isClosed_preimage.mp hb.closed),
      fun {x y} _ hx => (Subsingleton.elim x y) ▸ hx⟩
  let := h.weak_local
  let := Fintype.ofFinite J
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨U,hu⟩ := Prism.triangulation (ι := fun _ : J => ι)
    (X := fun _ => X) (fun _ => T)
  obtain ⟨V,hV⟩ := (hu.acts h.orbit).quotient hp ho
  exact ⟨_,V,fun B hb => hV B (hu.locus ha hb)⟩

theorem triangulable (ht : Triangulable X) : Triangulable Y := by
  obtain ⟨ι,⟨T⟩⟩ := ht
  obtain ⟨κ,V,_⟩ := h.cells (A := fun _ : Unit => univ) (T := T) (fun _ => OnFaces.univ)
  exact ⟨κ,⟨V⟩⟩

end PowerOrbit
end ANNS.ChapterIII.Triangulations
