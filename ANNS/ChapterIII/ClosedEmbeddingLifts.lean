module

public import ANNS.ChapterIII.EmbeddingDirectImage
public import ANNS.ChapterIII.QuotientDescent
public import ANNS.ChapterIII.ClosedSubspace

/-! # ANNS III.2.28. Coverage of the image from the sectionwise kernel condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace ClosedEmbedding

variable {S L : LocRingSpC} {i : S ⟶ R} {f g : T ⟶ S}

open TopCat.Presheaf

structure Presentation (i : S ⟶ R) : Prop where
  closed : Topology.IsClosedEmbedding i.val.base
  lifts : RingQuotient.HasLocalLifts i.val.c

abbrev direct (i : S ⟶ R) :=
  (Embedding.direct i.val.base).obj S.space.sheaf

abbrev Kills (i : S ⟶ R) (u : T ⟶ R) :=
  RingQuotient.Kills (B := direct i) (C := direct u) i.val.c u.val.c

variable (hi : Presentation i) {u : T ⟶ R}

include hi in
theorem surjective (y : S.space) : Function.Surjective (i.val.stalkMap y) := by
  have h : Function.Bijective
      (S.space.presheaf.stalkPushforward CommRingCat i.val.base y) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (stalkPushforward.stalkPushforward_iso_of_isInducing _ hi.closed.isInducing _ _)
  exact h.2.comp (RingQuotient.germ_surjective _ hi.lifts (i.val.base y))

include hi in
theorem in_image (h : Kills i u) (p : T.space) : u.val.base p ∈ Set.range i.val.base := by
  by_contra hn
  let D : Opens R.space := ⟨(Set.range i.val.base)ᶜ,hi.closed.isClosed_range.isOpen_compl⟩
  have he : i.val.c.app (op D) 1 = 0 := by
    apply TopCat.Presheaf.section_ext S.space.sheaf ((Opens.map i.val.base).obj D)
    exact fun y hy ↦ False.elim (hy ⟨y,rfl⟩)
  have e := h D 1 he
  let q : (Opens.map u.val.base).obj D := ⟨p,hn⟩
  have one : (1 : Sections T.space ((Opens.map u.val.base).obj D)) = 0 :=
    (map_one (u.val.c.app (op D)).hom).symm.trans e
  exact one_ne_zero ((map_one (T.value q)).symm.trans
    ((congrArg (T.value q) one).trans (map_zero _)))

def base (hi : Presentation i) (h : Kills i u) : T.space.toTopCat ⟶ S.space.toTopCat :=
  TopCat.ofHom ⟨fun p ↦ (in_image hi h p).choose,by
    rw [hi.closed.isInducing.continuous_iff]
    exact u.val.base.hom.continuous.congr fun p ↦ (in_image hi h p).choose_spec.symm⟩

theorem base_comp (hi : Presentation i) (h : Kills i u) : base hi h ≫ i.val.base = u.val.base := by
  ext p
  exact (in_image hi h p).choose_spec

end ClosedEmbedding

end ANNS.ChapterIII.ComplexGeometry
