module

public import ANNS.ChapterII.TensorStalkSkyHom
public import ANNS.ChapterII.TensorStalkCriterion

/-! # ANNS after II.3.104, Stacks 01CB. The adjunction at a point and its value on a representative. -/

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

def homEquiv (x : X) (M : Modules.Mod X) (A : ModuleCat.{u} (X.presheaf.stalk x)) :
    ((point x).obj M ⟶ A) ≃ (M ⟶ (functor x).obj A) where
  toFun l := extend (M := M) (x := x) (A := A) l.hom
  invFun f := ModuleCat.ofHom (adjoint (M := M) (x := x) (A := A) f)
  left_inv l := congrArg (fun g : stalk M x →ₗ[X.presheaf.stalk x] A ↦ ModuleCat.ofHom g)
    ((linearHom M x A).left_inv l.hom)
  right_inv f := (linearHom M x A).right_inv f

theorem left_natural (x : X) {A : ModuleCat.{u} (X.presheaf.stalk x)}
    (f : M ⟶ N) (l : (point x).obj N ⟶ A) :
    homEquiv x M A ((point x).map f ≫ l) = f ≫ homEquiv x N A l := by
  ext U s
  apply ext x A
  intro hu
  exact congrArg l.hom (pointMap_germ f hu s)

def adjunction (x : X) : point x ⊣ functor x :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv x
    homEquiv_naturality_left_symm := by
      intro M' M A a b
      apply (homEquiv x M' A).injective
      rw [left_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    homEquiv_naturality_right := fun _ _ ↦ rfl }

theorem unit_apply (M : Modules.Mod X) (hu : x ∈ U) (s : sec M U) :
    read x (stalk M x) (((adjunction x).unit.app M).val.app (op U) s) hu = germ M hu s := rfl

theorem counit (A : ModuleCat.{u} (X.presheaf.stalk x)) :
    (adjunction x).counit.app A = (pointIso x).inv.app A := by
  apply ConcreteCategory.hom_ext
  intro z
  exact congrArg (equiv x A).symm (pointMap_id (M := supported x A) z)

end Sky

end ANNS.ChapterII.Ringed.TensorStalk
