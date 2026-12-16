module

public import ANNS.ChapterII.TensorHomCurry

/-! # ANNS II.3.103–108. Evaluation for unrestricted objects and inverse laws. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorHom

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T : Opens X} {M N P Q : Modules.Mod X}


open InternalHom

def applyMap (M N : Modules.Mod X) (U : Opens X) :
    sec (homSheaf M N) U →ₗ[R X U] sec M U →ₗ[R X U] sec N U where
  toFun a := atOpen a le_rfl
  map_add' _ _ := rfl
  map_smul' r a := by
    change resR (le_refl U) r • atOpen a le_rfl = r • _
    rw [Atlas.idR]

variable (g : M ⟶ homSheaf N P)

def uncurried : Bilinear M N P where
  component U := (applyMap N P U).comp (g.val.app (op U)).hom
  restrict := by
    intro U V i a b
    refine (natural (g.val.app (op U) a) le_rfl i b).trans ?_
    exact congrArg (fun s ↦ applyMap N P V s (resM i b))
      (PresheafOfModules.naturality_apply g.val (homOfLE i).op a).symm

def uncurry : (Modules.tensor N).obj M ⟶ P := (uncurried g).lift

theorem uncurry_apply (a : sec M U) (b : sec N U) :
    (uncurry g).val.app (op U) (pureTensor a b) =
      atOpen (g.val.app (op U) a) le_rfl b :=
  (uncurried g).lift_pure a b

theorem uncurry_curry (f : (Modules.tensor N).obj M ⟶ P) :
    uncurry (curry f) = f := by
  apply pure_ext
  intro U a b
  rw [uncurry_apply,curry_apply,Framing.resM_id]

theorem curry_uncurry : curry (uncurry g) = g := by
  ext1
  ext1 U
  apply ConcreteCategory.hom_ext
  intro a
  apply InternalHom.ext
  intro V k b
  rw [curry_apply,uncurry_apply]
  exact congrArg (fun s ↦ applyMap N P V s b)
    (PresheafOfModules.naturality_apply g.val (homOfLE k).op a)

end ANNS.ChapterII.Ringed.TensorHom
