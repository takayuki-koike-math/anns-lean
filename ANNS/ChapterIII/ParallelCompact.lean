module

public import ANNS.ChapterIII.ParallelTopology

/-! # ANNS III.2.71–72. Compacta in disjoint sums and the manifold charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

attribute [local instance] Family.open_enter
variable (P : Family ι R) (Q : Family ι S)

theorem Family.manifold [Countable ι] (h : ∀ i, IsComplexManifold (P.obj i)) :
    IsComplexManifold P.total := by
  have k := P.complex (fun i => example_2_31_i (h i))
  refine ⟨k.hausdorff,k.countable,?_⟩
  intro x
  obtain ⟨i,y,rfl⟩ := P.covered x
  obtain ⟨n,hn⟩ := (h i).chart y
  exact ⟨n,hn.open_image (P.enter i)⟩

theorem Family.compact_slice {K : Set P.total.space} (h : IsCompact K) (i : ι) :
    IsCompact ((P.enter i).val.base ⁻¹' K) := by
  apply (embedding (P.enter i)).isEmbedding.isCompact_iff.mpr
  rw [image_preimage_eq_inter_range]
  exact h.inter_right (P.clopen i).isClosed

theorem Family.compact_of_slices {K : Set P.total.space} {A : Set ι} (ha : A.Finite)
    (hs : P.index '' K ⊆ A)
    (h : ∀ i ∈ A, IsCompact ((P.enter i).val.base ⁻¹' K)) : IsCompact K := by
  have he : K = ⋃ i ∈ A, (P.enter i).val.base '' ((P.enter i).val.base ⁻¹' K) := by
    ext x
    constructor
    · intro hx
      refine mem_iUnion₂.mpr ⟨P.index x,hs ⟨x,hx,rfl⟩,?_⟩
      rw [image_preimage_eq_inter_range]
      exact ⟨hx,(P.mem_range _ x).mpr rfl⟩
    intro hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact image_preimage_subset _ _ hx
  exact he.symm ▸ ha.isCompact_biUnion (fun i hi =>
    (h i hi).image (embedding (P.enter i)).continuous)

theorem Family.compact_iff {K : Set P.total.space} :
    IsCompact K ↔ (P.index '' K).Finite ∧ ∀ i, IsCompact ((P.enter i).val.base ⁻¹' K) :=
  ⟨fun h => ⟨P.compact_indices h,P.compact_slice h⟩,
    fun h => P.compact_of_slices h.1 Subset.rfl (fun i _ => h.2 i)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
