module

public import ANNS.ChapterII.TensorStalkLocal

/-! # ANNS II.3.103–108. The universal property of the sheafified tensor in terms of compatible local pairings. -/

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


structure Bilinear (M N P : Modules.Mod X) where
  component : ∀ U : Opens X, sec M U →ₗ[R X U] sec N U →ₗ[R X U] sec P U
  restrict : ∀ {U V : Opens X} (i : V ≤ U) (a : sec M U) (b : sec N U),
    resM i (component U a b) = component V (resM i a) (resM i b)

namespace Bilinear
variable (B : Bilinear M N P)

def presheaf : raw M N ⟶ (underlying X).obj P where
  app U := ModuleCat.ofHom (TensorProduct.lift (B.component U.unop))
  naturality := by
    intro U V i
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    exact (B.restrict i.unop.le a b).symm

def lift : (Modules.tensor N).obj M ⟶ P :=
  ((Twist.adj X).homEquiv (raw M N) ((𝟭 _).obj P)).symm B.presheaf

theorem lift_pure (a : sec M U) (b : sec N U) :
    B.lift.val.app (op U) (pureTensor a b) = B.component U a b := by
  have he := ((Twist.adj X).homEquiv (raw M N) P).apply_symm_apply B.presheaf
  rw [Adjunction.homEquiv_unit] at he
  exact congrArg (fun g ↦ g.app (op U) (a ⊗ₜ[R X U] b)) he

end Bilinear

theorem pure_ext {f g : (Modules.tensor N).obj M ⟶ P}
    (h : ∀ (U : Opens X) (a : sec M U) (b : sec N U),
      f.val.app (op U) (pureTensor a b) = g.val.app (op U) (pureTensor a b)) :
    f = g := by
  apply ((Twist.adj X).homEquiv (raw M N) P).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  ext1 U
  apply ModuleCat.MonoidalCategory.tensor_ext
  exact h U.unop

end ANNS.ChapterII.Ringed.TensorHom
