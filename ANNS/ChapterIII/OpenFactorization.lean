module

public import ANNS.ChapterIII.ComplexModels

/-! # ANNS III.2.31. Factoring arrows over an open chart in the complex locally ringed category -/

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

namespace OpenLift

variable {S L : LocRingSpC} (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]

open LocallyRingedSpace.IsOpenImmersion

def factor (u : T ⟶ R) (h : Set.range u.val.base ⊆ Set.range i.val.base) : T ⟶ S := by
  let a := lift i.val u.val h
  refine ⟨a,fun z ↦ ?_⟩
  exact (congrArg (a.c.app (op ⊤)) (i.property z).symm).trans
    ((congrArg (fun j : T.space ⟶ R.space ↦
      (show Sections T.space ⊤ from j.c.app (op ⊤) (R.scalar z)))
      (lift_fac i.val u.val h)).trans (u.property z))

theorem factor_comp (u : T ⟶ R) (h : Set.range u.val.base ⊆ Set.range i.val.base) :
    factor i u h ≫ i = u :=
  Subtype.ext (lift_fac i.val u.val h)

theorem mono : Mono i := by
  constructor
  intro T a b h
  exact Subtype.ext ((cancel_mono i.val).mp (congrArg Subtype.val h))

def image : Opens R.space :=
  ⟨Set.range i.val.base,(show LocallyRingedSpace.IsOpenImmersion i.val from inferInstance).base_open.isOpen_range⟩

theorem incl_open (R : LocRingSpC) (U : Opens R.space) :
    LocallyRingedSpace.IsOpenImmersion (LocRingSpC.inclusion R U).val :=
  LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _

theorem incl_range (R : LocRingSpC) (U : Opens R.space) :
    Set.range (LocRingSpC.inclusion R U).val.base = (U : Set R.space) := by
  ext p
  exact ⟨fun ⟨q,h⟩ ↦ h ▸ q.property,fun h ↦ ⟨⟨p,h⟩,rfl⟩⟩

end OpenLift

end ANNS.ChapterIII.ComplexGeometry
