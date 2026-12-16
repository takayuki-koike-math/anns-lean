module

public import ANNS.ChapterII.InternalHomFunctor

/-! # ANNS II.3.103, II.3.108. The section formula on every open subsite, with restriction and postcomposition. -/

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

def under (h : V ≤ U) : Over U := Over.mk (homOfLE h)

def ofRestrictedHom (a : M.over U ⟶ N.over U) : sections M N U := by
  refine ⟨fun j ↦ (a.val.app (op (under j.property))).hom,?_⟩
  intro V W i j s
  let f : under (j.trans i) ⟶ under i := Over.homMk (homOfLE j)
  exact (PresheafOfModules.naturality_apply a.val f.op s).symm

def toRestrictedHom (s : sections M N U) : M.over U ⟶ N.over U where
  val := {
    app V := ModuleCat.ofHom (atOpen s V.unop.hom.le)
    naturality := by
      intro V W f
      ext x
      exact (natural s V.unop.hom.le f.unop.left.le x).symm }

def localHom (M N : Modules.Mod X) (U : Opens X) :
    (M.over U ⟶ N.over U) ≃ sec (homSheaf M N) U where
  toFun := ofRestrictedHom
  invFun := toRestrictedHom
  left_inv _ := by ext; rfl
  right_inv _ := rfl

theorem localHom_apply (a : M.over U ⟶ N.over U) (h : V ≤ U) (x : sec M V) :
    atOpen (localHom M N U a) h x = a.val.app (op (under h)) x := rfl

theorem localHom_restrict (a : M.over U ⟶ N.over U) (h : V ≤ U) (k : W ≤ V)
    (x : sec M W) :
    atOpen (resM (M := homSheaf M N) h (localHom M N U a)) k x =
      a.val.app (op (under (k.trans h))) x := rfl

theorem localHom_post (a : M.over U ⟶ N.over U) (b : N ⟶ P) (h : V ≤ U)
    (x : sec M V) :
    atOpen ((post M b).val.app (op U) (localHom M N U a)) h x =
      b.val.app (op V) (a.val.app (op (under h)) x) := rfl

end ANNS.ChapterII.Ringed.InternalHom
