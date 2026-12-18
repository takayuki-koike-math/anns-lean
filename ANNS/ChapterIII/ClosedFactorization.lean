module

public import ANNS.ChapterIII.StalkCancellation
public import ANNS.ChapterIII.ClosedLiftSharp

/-! # ANNS III.2.28. Universal property for presentations by a closed embedding -/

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

theorem Presentation.mono (hi : Presentation i) : Mono i :=
  ClosedEmbedding.mono hi.closed.injective (surjective hi)

variable {u : T ⟶ R}

theorem kills_comp (a : T ⟶ S) : Kills i (a ≫ i) := by
  intro U s e
  change a.val.c.app (op ((Opens.map i.val.base).obj U)) (i.val.c.app (op U) s) = 0
  let j := a.val.c.app (op ((Opens.map i.val.base).obj U))
  exact (congrArg j e).trans (map_zero j.hom)

theorem Presentation.factor (hi : Presentation i) (h : Kills i u) :
    ∃! a : T ⟶ S, a ≫ i = u := by
  obtain ⟨w,hw⟩ := lift_sharp hi (base hi h) u.val.toHom (base_comp hi h) h
  let a : T.space ⟶ S.space := ⟨w,lift_local hi hw⟩
  have hf : a ≫ i.val = u.val := LocallyRingedSpace.Hom.ext' hw
  have hc : LocRingSpC.Compatible T S a := by
    intro z
    rw [← i.property z]
    exact (congrArg (fun b : T.space ⟶ R.space ↦ (show Sections T.space ⊤ from
      b.c.app (op ⊤) (R.scalar z))) hf).trans (u.property z)
  let f : T ⟶ S := ⟨a,hc⟩
  have he : f ≫ i = u := Subtype.ext hf
  have := hi.mono
  exact ⟨f,he,fun b hb ↦ (cancel_mono i).mp (hb.trans he.symm)⟩

def lift (hi : Presentation i) (h : Kills i u) : T ⟶ S := (hi.factor h).exists.choose

theorem lift_comp (hi : Presentation i) (h : Kills i u) : lift hi h ≫ i = u :=
  (hi.factor h).exists.choose_spec

def compare (hi : Presentation i) (hu : Presentation u) (h : Kills i u) (k : Kills u i) :
    T ≅ S where
  hom := lift hi h
  inv := lift hu k
  hom_inv_id := by
    have := hu.mono
    rw [← cancel_mono u,Category.assoc,lift_comp,lift_comp,Category.id_comp]
  inv_hom_id := by
    have := hi.mono
    rw [← cancel_mono i,Category.assoc,lift_comp,lift_comp,Category.id_comp]

theorem compare_comp (hi : Presentation i) (hu : Presentation u) (h : Kills i u) (k : Kills u i) :
    (compare hi hu h k).hom ≫ i = u := lift_comp hi h

end ClosedEmbedding

end ANNS.ChapterIII.ComplexGeometry
