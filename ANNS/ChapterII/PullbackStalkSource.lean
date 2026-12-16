module

public import ANNS.ChapterII.PullbackStalkUnit

/-! # ANNS II.3.99 and II.3.107. The map on stalks induced by the inverse image unit is an isomorphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}

open TopCat.Presheaf

abbrev pointRing := stalkFunctor CommRingCat.{u} (X := X.carrier) x

abbrev unitPoint : Y.presheaf.stalk (atBase f x) ⟶ (scalarSource f).stalk x :=
  (unitSharp f).hom.stalkMap x

theorem unitPoint_germ (hu : atBase f x ∈ U) :
    Y.presheaf.germ U (atBase f x) hu ≫ unitPoint f x =
      unitTo f U ≫ (scalarSource f).germ (preimage f U) x hu :=
  PresheafedSpace.stalkMap_germ (unitSharp f).hom U x hu

theorem unitPoint_comparison :
    unitPoint f x ≫ (pointRing x).map (comparisonRing f) =
      stalkPullbackHom CommRingCat f.hom.base Y.presheaf x ≫
        (pointRing x).map (toSheafify (Opens.grothendieckTopology X) (presource f)) := by
  apply Y.presheaf.stalk_hom_ext
  intro U hu
  rw [← Category.assoc,unitPoint_germ,Category.assoc]
  rw [← Category.assoc (Y.presheaf.germ _ _ _) (stalkPullbackHom _ _ _ _),germ_stalkPullbackHom,
    Category.assoc]
  rw [stalkFunctor_map_germ,stalkFunctor_map_germ,← Category.assoc,comparison_unit,
    Category.assoc]

theorem unitPoint_iso : IsIso (unitPoint f x) := by
  have : IsIso (unitPoint f x ≫ (pointRing x).map (comparisonRing f)) := by
    rw [unitPoint_comparison]
    have : IsIso (stalkPullbackHom CommRingCat f.hom.base Y.presheaf x) :=
      (stalkPullbackIso CommRingCat f.hom.base Y.presheaf x).isIso_hom
    have : IsIso ((pointRing x).map (toSheafify (Opens.grothendieckTopology X) (presource f))) :=
      stalkFunctor_map_unit_toSheafify_isIso x _ (presource f)
    infer_instance
  have : IsIso (comparisonRing f) :=
    ((TopCat.Sheaf.forget _ _).mapIso ((TopCat.Sheaf.pullbackIso CommRingCat f.hom.base).app
      Y.sheaf)).isIso_hom
  exact IsIso.of_isIso_comp_right (unitPoint f x) ((pointRing x).map (comparisonRing f))

end ANNS.ChapterII.Ringed.PullbackStalk
