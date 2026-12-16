module

public import ANNS.ChapterII.TensorStalkSkyMap

/-! # ANNS after II.3.104, Stacks 01CB. The universal property of the skyscraper module via actual germs. -/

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
variable {A : Type u} [AddCommGroup A] [Module (X.presheaf.stalk x) A]

def atSection (l : stalk M x →ₗ[X.presheaf.stalk x] A) (U : Opens X) :
    sec M U →ₗ[R X U] sec (supported x A) U where
  toFun a := (show values x A U from fun hu ↦ l (germ M hu.down a))
  map_add' a b := by
    apply ext x A
    intro hu
    exact (congrArg l (map_add (germ M hu) a b)).trans (map_add l _ _)
  map_smul' r a := by
    apply ext x A
    intro hu
    exact (congrArg l (germ_smul hu r a)).trans (map_smul l _ _)

local instance (U : (Opens X)ᵒᵖ) (A : Type u) [AddCommGroup A] [Module (X.presheaf.stalk x) A] :
    Module ((ring X).obj.obj U) ((presheaf x A).obj U) := action x A U.unop

def extend (l : stalk M x →ₗ[X.presheaf.stalk x] A) : M ⟶ supported x A where
  val := {
    app U := ModuleCat.ofHom (atSection l U.unop)
    naturality := by
      intro U V h
      apply ConcreteCategory.hom_ext
      intro s
      apply ext x A
      intro hv
      exact congrArg l (germ_res h.unop.le s hv) }

theorem extend_apply (l : stalk M x →ₗ[X.presheaf.stalk x] A) (hu : x ∈ U) (a : sec M U) :
    read x A ((extend l).val.app (op U) a) hu = l (germ M hu a) := rfl

def adjoint (f : M ⟶ supported x A) : stalk M x →ₗ[X.presheaf.stalk x] A :=
  (equiv x A).symm.toLinearMap.comp (pointMap x f)

theorem adjoint_apply (f : M ⟶ supported x A) (hu : x ∈ U) (a : sec M U) :
    adjoint f (germ M hu a) = read x A (f.val.app (op U) a) hu := by
  change (equiv x A).symm (pointMap x f (germ M hu a)) = _
  rw [pointMap_germ,equiv_symm_germ]

def linearHom (M : Modules.Mod X) (x : X) (A : Type u) [AddCommGroup A]
    [Module (X.presheaf.stalk x) A] :
    (stalk M x →ₗ[X.presheaf.stalk x] A) ≃ (M ⟶ supported x A) where
  toFun := extend
  invFun := adjoint
  left_inv l := by
    apply LinearMap.ext
    intro z
    obtain ⟨U,_,hu,s,rfl⟩ := rep (show x ∈ (⊤ : Opens X) from trivial) z
    rw [adjoint_apply,extend_apply]
  right_inv f := by
    ext U s
    apply ext x A
    intro hu
    exact adjoint_apply f hu s

end Sky

end ANNS.ChapterII.Ringed.TensorStalk
