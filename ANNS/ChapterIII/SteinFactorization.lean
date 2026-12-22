module

public import ANNS.ChapterIII.OkaAnalyticSpace
public import ANNS.ChapterIII.OkaComplexSpace
public import ANNS.ChapterIII.FiniteHolomorphicMap
public import Oka.AnalyticSpaceSteinFactorization

/-! # ANNS III.2.170. Stein factorization on complex spaces, with arbitrary fibres and nilpotents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {X Y S W : LocRingSpC} {f : X ⟶ S} {π : X ⟶ Y} {ν : Y ⟶ S}

/-- This is the natural map on the original sheaves of commutative rings. -/
abbrev structureMap (π : X ⟶ Y) :
    Y.space.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat π.val.base).obj X.space.sheaf :=
  ANNS.ChapterII.Ringed.sharp (ThickModel.ringed π)

theorem iso_iff_bijective (π : X ⟶ Y) :
    IsIso (structureMap π) ↔
      ∀ U : Opens Y.space, Function.Bijective (π.val.c.app (op U)) := by
  constructor
  · intro a U
    have k : IsIso (structureMap π).hom :=
      (TopCat.Sheaf.forget CommRingCat Y.space.toTopCat).map_isIso (structureMap π)
    exact (ConcreteCategory.isIso_iff_bijective _).mp
      (show IsIso ((structureMap π).hom.app (op U)) from inferInstance)
  intro b
  have k : IsIso (structureMap π).hom := by
    have : ∀ U, IsIso ((structureMap π).hom.app U) :=
      fun U ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (b U.unop)
    exact NatIso.isIso_of_isIso_app _
  let F := TopCat.Sheaf.forget CommRingCat Y.space.toTopCat
  have : IsIso (F.map (structureMap π)) := k
  exact isIso_of_reflects_iso (structureMap π) F

/-- All arrows and equalities are in the ANNS category over ℂ. -/
structure IsFactorization (f : X ⟶ S) (π : X ⟶ Y) (ν : Y ⟶ S) : Prop where
  complex : IsComplexSpace Y
  factor : π ≫ ν = f
  proper : IsProperMap π.val.base
  onto : Function.Surjective π.val.base
  connected : ∀ y, IsConnected (π.val.base ⁻¹' {y})
  finite : ComplexGeometry.Atlas.Ramification.FiniteMap ν
  structure_iso : IsIso (structureMap π)

theorem factorization (h : IsComplexSpace X) (s : IsComplexSpace S) (f : X ⟶ S)
    (p : IsProperMap f.val.base) :
    ∃ (Y : LocRingSpC) (π : X ⟶ Y) (ν : Y ⟶ S), IsFactorization f π ν := by
  obtain ⟨T,q,k,t⟩ := Oka.Grauert.AnalyticSpace.stein_factorization
    (OkaSpace.holomorphic h s f) p
  refine ⟨OkaSpace.object T,OkaSpace.map q,OkaSpace.map k,OkaSpace.complex T,
    congrArg OkaSpace.map t.factor,t.projection.proper,t.projection.onto,
    t.projection.connected,⟨t.proper,t.finite.finite⟩,?_⟩
  exact (iso_iff_bijective _).mpr t.projection.sections

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization

