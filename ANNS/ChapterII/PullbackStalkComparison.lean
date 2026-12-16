module

public import ANNS.ChapterII.PullbackStalkSky

/-! # ANNS II.3.99 and II.3.107. The stalk of pullback is the scalar extension along the actual stalk map. -/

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

def atPullback : inverse f ⋙ point x ⊣ Sky.functor x ⋙ direct f :=
  (proposition_3_99_ii f).comp (Sky.adjunction x)

def atExtension : point (atBase f x) ⋙ extend f x ⊣ Sky.functor x ⋙ direct f :=
  Adjunction.ofNatIsoRight
    ((Sky.adjunction (atBase f x)).comp (ModuleCat.extendRestrictScalarsAdj.{u} (sharp f x)))
    (rightIso f x)

def comparison : point (atBase f x) ⋙ extend f x ≅ inverse f ⋙ point x :=
  (atExtension f x).leftAdjointUniq (atPullback f x)

variable (M : Modules.Mod Y)

abbrev algebra := (sharp f x).toAlgebra

abbrev base (M : Modules.Mod Y) :=
  letI := algebra f x
  X.presheaf.stalk x ⊗[Y.presheaf.stalk (atBase f x)] stalk M (atBase f x)

def linearEquiv :
    letI := algebra f x
    X.presheaf.stalk x ⊗[Y.presheaf.stalk (atBase f x)] stalk M (atBase f x) ≃ₗ[X.presheaf.stalk x]
      stalk ((inverse f).obj M) x :=
  ((comparison f x).app M).toLinearEquiv

def pullSection (U : Opens Y) (v : sec M U) : sec ((inverse f).obj M) (preimage f U) :=
  ((proposition_3_99_ii f).unit.app M).val.app (op U) v

theorem pullSection_res {D : Opens Y} (k : D ≤ U) (v : sec M U) :
    pullSection f M D (resM k v) =
      resM ((Opens.map f.hom.base).map (homOfLE k)).le (pullSection f M U v) :=
  PresheafOfModules.naturality_apply ((proposition_3_99_ii f).unit.app M).val (homOfLE k).op v

theorem comparison_hom :
    (atExtension f x).homEquiv M ((point x).obj ((inverse f).obj M))
      ((comparison f x).hom.app M) =
        (atPullback f x).unit.app M :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ M

end ANNS.ChapterII.Ringed.PullbackStalk
