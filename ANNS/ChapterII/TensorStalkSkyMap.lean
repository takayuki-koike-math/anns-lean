module

public import ANNS.ChapterII.TensorStalkSkyPoint

/-! # ANNS after II.3.104, Stacks 01CB. An injection of stalk modules is realized by a monomorphism of sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

namespace Sky
variable {A C : Type u} [AddCommGroup A] [Module (X.presheaf.stalk x) A]
    [AddCommGroup C] [Module (X.presheaf.stalk x) C]
    (f : A →ₗ[X.presheaf.stalk x] C)

def actionMap (U : Opens X) : sec (supported x A) U →ₗ[R X U] sec (supported x C) U where
  toFun a := (show values x C U from fun h ↦ f (read x A a h.down))
  map_add' a b := ext x C (fun hu ↦ map_add f (read x A a hu) (read x A b hu))
  map_smul' r a := ext x C (fun hu ↦ map_smul f (germR hu r) (read x A a hu))

local instance (U : (Opens X)ᵒᵖ) (A : Type u) [AddCommGroup A] [Module (X.presheaf.stalk x) A] :
    Module ((ring X).obj.obj U) ((presheaf x A).obj U) := action x A U.unop

def map : supported x A ⟶ supported x C where
  val := {
    app U := ModuleCat.ofHom (actionMap f U.unop)
    naturality := fun _ ↦ rfl }

theorem read_map (hu : x ∈ U) (a : sec (supported x A) U) :
    read x C ((map f).val.app (op U) a) hu = f (read x A a hu) := rfl

theorem mono (hf : Function.Injective f) : Mono (map f) where
  right_cancellation := by
    intro M g h e
    ext U a
    apply ext x A
    intro hu
    apply hf
    exact congrArg (fun z : M ⟶ supported x C ↦ read x C (z.val.app U a) hu) e

theorem equiv_map (a : A) :
    pointMap x (map f) (equiv x A a) = equiv x C (f a) :=
  pointMap_germ (map f) (show x ∈ (⊤ : Opens X) from trivial) (constant x A ⊤ a)

def functor (x : X) : ModuleCat.{u} (X.presheaf.stalk x) ⥤ Modules.Mod X where
  obj A := supported x A
  map f := map f.hom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def pointIso (x : X) : 𝟭 (ModuleCat.{u} (X.presheaf.stalk x)) ≅ functor x ⋙ point x :=
  NatIso.ofComponents (fun A ↦ (equiv x A).toModuleIso)
    (fun f ↦ ConcreteCategory.hom_ext _ _ (fun a ↦ (equiv_map f.hom a).symm))

end Sky

end ANNS.ChapterII.Ringed.TensorStalk
