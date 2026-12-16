module

public import ANNS.ChapterII.InternalHomPairing
public import ANNS.ChapterII.RingedTwistAssoc

/-! # ANNS II.3.103, II.3.108. Postcomposition commutes with the map from the tensor product before sheafification. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

open scoped TensorProduct
open MonoidalCategory

local instance (M N : Modules.Mod X) (V : (Opens X)ᵒᵖ) :
    Module (X.presheaf.obj V) ((groups M N).obj V) :=
  inferInstanceAs (Module (R X V.unop) (sections M N V.unop))

def preTensor (M N : Modules.Mod X) :
    ((underlying X).obj N ⊗ (underlying X).obj (dual M)) ⟶
    (underlying X).obj (homSheaf M N) where
  app V := ModuleCat.ofHom (onTensor M N V.unop)
  naturality := by
    intro V W f
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    exact (rankOne_res x y f.unop.le).symm

theorem post_rankOne (q : N ⟶ P) (s : sec N U) (f : sections M (scalars X) U) :
    postMap M q U (rankOne s f) = rankOne (q.val.app (op U) s) f := by
  apply ext
  intro V k a
  change q.val.app (op V) (eval f k a • resM k s) = eval f k a • resM k _
  rw [map_smul]
  exact congrArg (eval f k a • ·) (PresheafOfModules.naturality_apply q.val (homOfLE k).op s)

theorem preTensor_natural (M : Modules.Mod X) (q : N ⟶ P) :
    ((underlying X).map q ▷ (underlying X).obj (dual M)) ≫ preTensor M P =
      preTensor M N ≫ (underlying X).map (post M q) := by
  ext1 U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro s f
  exact (post_rankOne q s f).symm

def pairing (M : Modules.Mod X) : Modules.tensor (dual M) ⟶ functor M where
  app N := (sheafify X).map (preTensor M N) ≫ (Twist.adj X).counit.app _
  naturality := by
    intro N P q
    change (sheafify X).map ((underlying X).map q ▷ (underlying X).obj (dual M)) ≫
      (sheafify X).map (preTensor M P) ≫ (Twist.adj X).counit.app _ = _ ≫ post M q
    rw [← Category.assoc,← Functor.map_comp,preTensor_natural,Functor.map_comp,Category.assoc,
      Category.assoc]
    exact congrArg ((sheafify X).map (preTensor M N) ≫ ·)
      ((Twist.adj X).counit.naturality (post M q))

end ANNS.ChapterII.Ringed.InternalHom
