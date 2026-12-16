module

public import ANNS.ChapterII.TensorHomUncurry
public import ANNS.ChapterII.InternalHomDualMap

/-! # ANNS II.3.103–108. The closed structure on the category of sheaves of modules. -/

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

def equiv (M N P : Modules.Mod X) :
    ((Modules.tensor N).obj M ⟶ P) ≃ (M ⟶ homSheaf N P) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry

theorem uncurry_left (u : M ⟶ Q) (g : Q ⟶ homSheaf N P) :
    uncurry (u ≫ g) = (Modules.tensor N).map u ≫ uncurry g := by
  apply pure_ext
  intro U a b
  change _ = (uncurry g).val.app (op U) (((Modules.tensor N).map u).val.app (op U)
    (pureTensor a b))
  rw [uncurry_apply,pureTensor_first,uncurry_apply]
  rfl

theorem uncurry_right (g : M ⟶ homSheaf N P) (u : P ⟶ Q) :
    uncurry (g ≫ post N u) = uncurry g ≫ u := by
  apply pure_ext
  intro U a b
  change _ = u.val.app (op U) ((uncurry g).val.app (op U) (pureTensor a b))
  rw [uncurry_apply,uncurry_apply]
  rfl

theorem uncurry_pre (g : M ⟶ homSheaf N P) (u : Q ⟶ N) :
    uncurry (g ≫ pre u P) = (tensorSecond M).map u ≫ uncurry g := by
  apply pure_ext
  intro U a b
  change _ = (uncurry g).val.app (op U) (((tensorSecond M).map u).val.app (op U)
    (pureTensor a b))
  rw [uncurry_apply,pureTensor_second,uncurry_apply]
  rfl

def adjunction (N : Modules.Mod X) : Modules.tensor N ⊣ InternalHom.functor N :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun M P ↦ equiv M N P
    homEquiv_naturality_left_symm := fun f g ↦ uncurry_left f g
    homEquiv_naturality_right := by
      intro M P Q f g
      apply (equiv M N Q).symm.injective
      change uncurry (curry (f ≫ g)) = uncurry (curry f ≫ post N g)
      rw [uncurry_right,uncurry_curry,uncurry_curry] }

def evaluate (M N : Modules.Mod X) :
    (Modules.tensor M).obj (homSheaf M N) ⟶ N :=
  uncurry (𝟙 (homSheaf M N))

theorem evaluate_apply (s : sec (homSheaf M N) U) (t : sec M U) :
    (evaluate M N).val.app (op U) (pureTensor s t) = atOpen s le_rfl t :=
  uncurry_apply _ _ _

end ANNS.ChapterII.Ringed.TensorHom
