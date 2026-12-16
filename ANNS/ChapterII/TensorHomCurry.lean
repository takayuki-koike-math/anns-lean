module

public import ANNS.ChapterII.TensorHomBilinear

/-! # ANNS II.3.103–108. Currying over every subopen. -/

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

theorem pure_add₁ (a b : sec M U) (z : sec N U) :
    pureTensor (a + b) z = pureTensor a z + pureTensor b z := by
  rw [pureTensor, TensorProduct.add_tmul, map_add]
  rfl

theorem pure_add₂ (z : sec M U) (a b : sec N U) :
    pureTensor z (a + b) = pureTensor z a + pureTensor z b := by
  rw [pureTensor, TensorProduct.tmul_add, map_add]
  rfl

theorem pure_smul₁ (a : sec M U) (b : sec N U) (r : R X U) :
    pureTensor (r • a) b = r • pureTensor a b := by
  rw [pureTensor, ← TensorProduct.smul_tmul', map_smul]
  rfl

theorem pure_smul₂ (a : sec M U) (b : sec N U) (r : R X U) :
    pureTensor a (r • b) = r • pureTensor a b := by
  rw [pureTensor, TensorProduct.tmul_smul, map_smul]
  rfl

variable (f : (Modules.tensor N).obj M ⟶ P)

def localCurry (a : sec M U) : sections N P U := by
  refine ⟨fun i ↦ (f.val.app (op i.val)).hom.comp
    ((toTensor M N i.val).comp (TensorProduct.mk _ _ _ (resM i.property a))),?_⟩
  intro V W j k z
  change resM k (f.val.app (op V) (pureTensor (resM j a) z)) =
    f.val.app (op W) (pureTensor (resM (k.trans j) a) (resM k z))
  refine (PresheafOfModules.naturality_apply f.val (homOfLE k).op _).symm.trans ?_
  exact congrArg (f.val.app (op W)) ((pureTensor_res k (resM j a) z).trans (by rw [res_comp]))

theorem local_apply (a : sec M U) (k : V ≤ U) (z : sec N V) :
    atOpen (localCurry f a) k z = f.val.app (op V) (pureTensor (resM k a) z) := rfl

def curryMap (U : Opens X) : sec M U →ₗ[R X U] sections N P U where
  toFun := localCurry f
  map_add' a b := by
    apply InternalHom.ext
    intro V i z
    change atOpen (localCurry f (a+b)) i z =
      atOpen (localCurry f a) i z + atOpen (localCurry f b) i z
    rw [local_apply,local_apply,local_apply,res_add,pure_add₁,map_add]
  map_smul' r a := by
    apply InternalHom.ext
    intro V i z
    change atOpen (localCurry f (r • a)) i z = resR i r • atOpen (localCurry f a) i z
    rw [local_apply,local_apply,res_smul,pure_smul₁,map_smul]

local instance (U : (Opens X)ᵒᵖ) :
    Module ((ring X).obj.obj U) ((groups N P).obj U) :=
  inferInstanceAs (Module (R X U.unop) (sections N P U.unop))

def curry : M ⟶ homSheaf N P where
  val := {
    app U := ModuleCat.ofHom (curryMap f U.unop)
    naturality := by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro a
      apply InternalHom.ext
      intro W k z
      exact congrArg (fun v ↦ f.val.app (op W) (pureTensor v z))
        (res_comp k i.unop.le a) }

theorem curry_apply (a : sec M U) (k : V ≤ U) (z : sec N V) :
    atOpen ((curry f).val.app (op U) a) k z =
      f.val.app (op V) (pureTensor (resM k a) z) := rfl

end ANNS.ChapterII.Ringed.TensorHom
