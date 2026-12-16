module

public import ANNS.ChapterII.InternalHomPairing
public import ANNS.ChapterII.InternalHomFunctor

/-! # ANNS II.3.103, II.3.108. Precomposition and the dual sheaf functor. -/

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


def preMap (u : M ⟶ N) (P : Modules.Mod X) (U : Opens X) :
    sections N P U →ₗ[R X U] sections M P U where
  toFun f := compose (ofHom u U) f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

attribute [local instance] sectionModule

def pre (u : M ⟶ N) (P : Modules.Mod X) : homSheaf N P ⟶ homSheaf M P where
  val := {
    app U := ModuleCat.ofHom (preMap u P U.unop)
    naturality := fun _ ↦ rfl }

theorem pre_apply (u : M ⟶ N) (f : sections N P U) (h : T ≤ U) (a : sec M T) :
    atOpen ((pre u P).val.app (op U) f) h a = atOpen f h (u.val.app (op T) a) := rfl

theorem pre_post (u : M ⟶ N) (v : P ⟶ Q) :
    pre u P ≫ post M v = post N v ≫ pre u Q := by ext; rfl

abbrev dualMap (u : M ⟶ N) : dual N ⟶ dual M := pre u (scalars X)

theorem dualMap_apply (u : M ⟶ N) (f : sec (dual N) U) (h : T ≤ U) (a : sec M T) :
    eval ((dualMap u).val.app (op U) f) h a = eval f h (u.val.app (op T) a) := rfl

def dualFunctor (X : RingedSpace.{u}) : (Modules.Mod X)ᵒᵖ ⥤ Modules.Mod X where
  obj M := dual M.unop
  map u := dualMap u.unop
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem dualMap_comp (u : M ⟶ N) (v : N ⟶ P) :
    dualMap (u ≫ v) = dualMap v ≫ dualMap u := by ext; rfl

end ANNS.ChapterII.Ringed.InternalHom
