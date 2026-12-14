module

public import ANNS.Foundations
public import Mathlib.Topology.ShrinkingLemma

/-! # Finite nonempty compact pieces subordinate to an open cover, ANNS I.8.17 -/

@[expose] public section
noncomputable section
open Set Function Topology

namespace ANNS

universe u v
variable {X : Type v} {ι : Type u} [TopologicalSpace X] (U : ι → Set X) (K : Set X)

/-- A finite family of nonempty compact pieces, with distinct original chart indices. -/
structure FiniteCompactPieces where
  Index : Type u
  finite : Fintype Index
  chart : Index → ι
  chart_injective : Injective chart
  piece : Index → Set X
  compact : ∀ i,IsCompact (piece i)
  nonempty : ∀ i,(piece i).Nonempty
  subset : ∀ i,piece i ⊆ K ∩ U (chart i)
  covers : K ⊆ ⋃ i,piece i

namespace FiniteCompactPieces

instance (P : FiniteCompactPieces U K) : Fintype P.Index := P.finite

variable {U K}

/-- Shrinking a finite cover of the compact Hausdorff space K gives the pieces in (28). -/
theorem exists_of_isCompact [T2Space X] (hK : IsCompact K)
    (hU : ∀ i,IsOpen (U i)) (hc : K ⊆ ⋃ i,U i) :
    Nonempty (FiniteCompactPieces U K) := by
  classical
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let V : s → Set K := fun i ↦ Subtype.val ⁻¹' U i.val
  have hV : ∀ i,IsOpen (V i) := fun i ↦ (hU i.val).preimage continuous_subtypeVal
  have hcov : ⋃ i,V i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs x.property)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨W,hW,hclosed,hsub⟩ := exists_iUnion_eq_closed_subset hV
    (fun _ ↦ Set.toFinite _) hcov
  let A := {i : s // (W i).Nonempty}
  refine ⟨{
    Index := A
    finite := Fintype.ofFinite A
    chart := fun i ↦ i.val.val
    chart_injective := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    piece := fun i ↦ Subtype.val '' W i.val
    compact := fun i ↦ (hclosed i.val).isCompact.image continuous_subtypeVal
    nonempty := fun i ↦ i.property.image Subtype.val
    subset := ?_
    covers := ?_ }⟩
  · rintro i x ⟨y,hy,rfl⟩
    exact ⟨y.property,hsub i.val hy⟩
  · intro x hx
    have hxW : (⟨x,hx⟩ : K) ∈ ⋃ i,W i := by rw [hW]; trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxW
    exact mem_iUnion.mpr ⟨⟨i,⟨⟨x,hx⟩,hi⟩⟩,⟨⟨x,hx⟩,hi,rfl⟩⟩

end FiniteCompactPieces
end ANNS
