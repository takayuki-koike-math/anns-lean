module

public import ANNS.ChapterII.TensorStalkAdjunction
public import ANNS.ChapterII.RingedComparison
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # ANNS II.3.99 and II.3.107. Pushing a skyscraper forward restricts scalars at the image point. -/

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

abbrev atBase := f.hom.base x
abbrev sharp : Y.presheaf.stalk (atBase f x) →+* X.presheaf.stalk x := (f.hom.stalkMap x).hom
abbrev preimage (U : Opens Y) := (Opens.map f.hom.base).obj U

theorem sharp_germ (hu : atBase f x ∈ U) (r : R Y U) :
    sharp f x (germR hu r) =
      germR (show x ∈ preimage f U from hu) ((f.hom.c.app (op U)).hom r) :=
  PresheafedSpace.stalkMap_germ_apply f.hom U x hu r

abbrev restrict := ModuleCat.restrictScalars.{u} (sharp f x)
abbrev extend := ModuleCat.extendScalars.{u,u,u} (sharp f x)
variable (A : ModuleCat.{u} (X.presheaf.stalk x))

abbrev sky := Sky.supported (atBase f x) ((restrict f x).obj A)
abbrev push := (direct f).obj (Sky.supported x A)

def onSections (U : Opens Y) : sec (sky f x A) U ≃ₗ[R Y U] sec (push f x A) U where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    funext h
    change sharp f x (germR (show atBase f x ∈ U from h.down) r) •
      (show A from Sky.read (atBase f x) ((restrict f x).obj A) s h.down) =
        germR (show x ∈ preimage f U from h.down) ((f.hom.c.app (op U)).hom r) •
          (show A from Sky.read (atBase f x) ((restrict f x).obj A) s h.down)
    rw [sharp_germ]

def skyIso : sky f x A ≅ push f x A :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (onSections f x A U.unop).toModuleIso) (fun {_ _} _ ↦ rfl))

def rightIso : restrict f x ⋙ Sky.functor (atBase f x) ≅ Sky.functor x ⋙ direct f :=
  NatIso.ofComponents (skyIso f x) (fun _ ↦ rfl)

end ANNS.ChapterII.Ringed.PullbackStalk
