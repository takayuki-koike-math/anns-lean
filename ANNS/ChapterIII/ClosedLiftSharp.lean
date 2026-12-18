module

public import ANNS.ChapterIII.ClosedEmbeddingLifts

/-! # ANNS III.2.28. Factoring the structure morphism using full faithfulness of direct image -/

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

include i in
theorem lift_sharp (hi : Presentation i)
    (k : T.space.toTopCat ⟶ S.space.toTopCat)
    (u : T.space.toPresheafedSpace ⟶ R.space.toPresheafedSpace) (e : k ≫ i.val.base = u.base)
    (h : ∀ (U : Opens R.space) (s : Sections R.space U),
      i.val.c.app (op U) s = 0 → u.c.app (op U) s = 0) :
    ∃ w : T.space.toPresheafedSpace ⟶ S.space.toPresheafedSpace, w ≫ i.val.toHom = u := by
  rcases u with ⟨b,c⟩
  change k ≫ i.val.base = b at e
  subst b
  let F := Embedding.direct i.val.base
  let G := (Embedding.direct k).obj T.space.sheaf
  have hh : RingQuotient.Kills (B := direct i) (C := F.obj G) i.val.c c := h
  let β : direct i ⟶ F.obj G := RingQuotient.induced hi.lifts hh
  let p := Embedding.fullyFaithful i.val.base hi.closed.isInducing
  let α : S.space.sheaf ⟶ G := p.preimage β
  refine ⟨⟨k,α.hom⟩,?_⟩
  have ha : F.map α = β := p.map_preimage β
  have hc : i.val.c ≫ (F.map α).hom = c := by
    rw [ha]
    exact RingQuotient.induced_comp hi.lifts hh
  change PresheafedSpace.Hom.toPshHom ⟨k ≫ i.val.base,i.val.c ≫ (F.map α).hom⟩ = _
  rw [hc]

theorem lift_local {u : T ⟶ R} (hi : Presentation i)
    {w : T.space.toPresheafedSpace ⟶ S.space.toPresheafedSpace}
    (e : w ≫ i.val.toHom = u.val.toHom) (p : T.space) : IsLocalHom (w.stalkMap p).hom := by
  have hc : IsLocalHom ((w ≫ i.val.toHom).stalkMap p).hom := by rw [e]; exact u.val.prop p
  rw [PresheafedSpace.stalkMap.comp] at hc
  constructor
  intro a ha
  obtain ⟨b,rfl⟩ := surjective hi (w.base p) a
  exact (hc.map_nonunit b ha).map
    (i.val.stalkMap (w.base p)).hom

end ClosedEmbedding

end ANNS.ChapterIII.ComplexGeometry
