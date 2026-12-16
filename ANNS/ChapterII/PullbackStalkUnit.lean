module

public import ANNS.ChapterII.PullbackStalkConverse
public import ANNS.ChapterII.RingedInverseImage
public import Mathlib.RingTheory.RingHom.Flat

/-! # ANNS II.3.99 and II.3.107. The unit on rings identifies the two coefficient stalks. -/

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

abbrev scalarSource : X.carrier.Presheaf CommRingCat.{u} := (sourceRinged f).presheaf

def unitSharp : sourceRinged f ⟶ Y :=
  definition_3_92 f.hom.base
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base).unit.app Y.sheaf)

abbrev presource : X.carrier.Presheaf CommRingCat.{u} :=
  (TopCat.Presheaf.pullback CommRingCat f.hom.base).obj Y.presheaf

abbrev comparisonRing : scalarSource f ⟶ CategoryTheory.sheafify (Opens.grothendieckTopology X) (presource f) :=
  ((TopCat.Sheaf.pullbackIso CommRingCat f.hom.base).hom.app Y.sheaf).hom

abbrev unitTo (U : Opens Y) : Y.presheaf.obj (op U) ⟶ (scalarSource f).obj (op (preimage f U)) :=
  (unitSharp f).hom.c.app (op U)

theorem comparison_unit (U : Opens Y) : unitTo f U ≫
    (comparisonRing f).app (op (preimage f U)) =
    ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base).unit.app
      Y.presheaf).app (op U) ≫
        (toSheafify (Opens.grothendieckTopology X) (presource f)).app (op (preimage f U)) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.hom.base
  let b := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f.hom.base)
    CommRingCat.{u} (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  have h := Adjunction.unit_leftAdjointUniq_hom_app a b Y.sheaf
  exact congrArg (fun t : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj
    ((presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u}).obj (presource f)) ↦ t.hom.app (op U)) h

end ANNS.ChapterII.Ringed.PullbackStalk
