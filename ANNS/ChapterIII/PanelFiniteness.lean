module

public import ANNS.ChapterIII.LocallyFinitePanels

/-! # Local finiteness under compact preimages and finite refinements -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace PanelGluing

variable {Y : Type} [TopologicalSpace Y] {S : ι → Set X}

theorem finite_over {J : ι → Type} [∀ i, Finite (J i)]
    (hl : LocallyFinite S) {V : Sigma J → Set X} (hs : ∀ a, V a ⊆ S a.1) :
    LocallyFinite V := by
  intro x
  obtain ⟨U,hU,hf⟩ := hl x
  refine ⟨U,hU,(hf.sigma (t := fun i => (univ : Set (J i))) (fun _ _ => finite_univ)).subset ?_⟩
  rintro a ⟨y,hy,hy'⟩
  exact ⟨⟨y,hs _ hy,hy'⟩,mem_univ _⟩

theorem proper_image [WeaklyLocallyCompactSpace Y] {f : X → Y}
    (hl : LocallyFinite S) (hp : IsProperMap f) :
    LocallyFinite (fun i => f '' S i) := by
  intro y
  obtain ⟨U,hU,hU'⟩ := exists_compact_mem_nhds y
  refine ⟨U,hU',(hl.finite_nonempty_inter_compact (hp.isCompact_preimage hU)).subset ?_⟩
  rintro i ⟨_,⟨x,hx,rfl⟩,h⟩
  exact ⟨x,hx,h⟩

theorem finite_range_sum {J : Type} {g : J → Set X}
    (hl : LocallyFinite S) (hg : LocallyFinite g) : LocallyFinite (Sum.elim S g) := by
  intro x
  obtain ⟨U,hU,hu⟩ := hl x
  obtain ⟨V,hV,hv⟩ := hg x
  refine ⟨U ∩ V,Filter.inter_mem hU hV,((hu.image Sum.inl).union (hv.image Sum.inr)).subset ?_⟩
  rintro (i|j) ⟨x,hx,hu,hv⟩
  · exact Or.inl ⟨i,⟨x,hx,hu⟩,rfl⟩
  exact Or.inr ⟨j,⟨x,hx,hv⟩,rfl⟩

end PanelGluing
end ANNS.ChapterIII.Triangulations
