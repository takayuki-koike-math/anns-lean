module

public import ANNS.ChapterIII.OkaRingedSpace

/-! # Maps of analytic spaces induce local homomorphisms on the actual ANNS stalks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {X Y Z : AnalyticSpace}

variable (f : X ⟶ Y)

def sharp : sheaf Y ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj (sheaf X) where
  hom := {
    app := fun U ↦
      let _ := Tensor.comm Y U.unop
      let _ := Tensor.comm X ((Opens.map f.base).op.obj U).unop
      CommRingCat.ofHom (f.lift.σ.hom.app U).hom
    naturality := by
      intro U V i
      ext s
      exact ConcreteCategory.congr_hom (f.lift.σ.hom.naturality i) s }

def ringed : (space X).toRingedSpace ⟶ (space Y).toRingedSpace :=
  definition_3_92 (X := (space X).toRingedSpace) (Y := (space Y).toRingedSpace) f.base (sharp f)

theorem at_map (x : X) (z : (presheaf Y).stalk (f.base x)) :
    atStalk X x ((ringed f).hom.stalkMap x z) = f.stalkMap x (atStalk Y (f.base x) z) := by
  obtain ⟨U,h,s,rfl⟩ := (presheaf Y).exists_germ_eq z
  refine (congrArg (atStalk X x)
    (PresheafedSpace.stalkMap_germ_apply (ringed f).hom U x h s)).trans ?_
  refine (atStalk_germ (X := X) (x := x) (U := Oka.Transfer.pre f.base U) h
    (Oka.Transfer.pull f.lift.σ U s)).trans ?_
  rw [atStalk_germ]
  exact (RegularSequence.pullAt_germ f.lift x h s).symm

theorem local_map (x : X) : IsLocalHom ((ringed f).hom.stalkMap x).hom := by
  constructor
  intro z hz
  have k : IsUnit (f.stalkMap x (atStalk Y (f.base x) z)) :=
    (at_map f x z) ▸ (hz.map (atStalk X x))
  have a := ((f.local x).map_nonunit _ k).map (atStalk Y (f.base x)).symm
  exact (atStalk Y (f.base x)).symm_apply_apply z ▸ a

def map : object X ⟶ object Y :=
  ⟨localMorph (ringed f) (local_map f), (AnalyticChart.preserves_iff _).mp f.linear⟩

theorem map_app (U : Opens Y) (s : Oka.Transfer.Coeff Y.R U) :
    (map f).val.c.app (op U) s = Oka.Transfer.pull f.lift.σ U s := rfl

theorem map_stalk (x : X) (s : ComplexGeometry.LocalRing (object Y) (f.base x)) :
    atStalk X x ((map f).val.stalkMap x s) = f.stalkMap x (atStalk Y (f.base x) s) :=
  at_map f x s

theorem map_onto (x : X) (h : Function.Surjective (f.stalkMap x)) :
    Function.Surjective ((map f).val.stalkMap x) := by
  intro z
  obtain ⟨s,e⟩ := h (atStalk X x z)
  obtain ⟨t,rfl⟩ := (atStalk Y (f.base x)).surjective s
  exact ⟨t,(atStalk X x).injective ((map_stalk f x t).trans e)⟩

theorem map_comp (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g := rfl
theorem map_id (X : AnalyticSpace) : map (𝟙 X) = 𝟙 (object X) := rfl

def functor : AnalyticSpace ⥤ LocRingSpC where
  obj := object
  map := map
  map_id := map_id
  map_comp := map_comp

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace



