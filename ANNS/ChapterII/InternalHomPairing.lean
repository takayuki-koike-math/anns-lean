module

public import ANNS.ChapterII.InternalHomFunctor

/-! # ANNS II.3.103, II.3.108. The canonical pairing with the dual module on an arbitrary ringed space. -/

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

abbrev scalars (X : RingedSpace.{u}) := SheafOfModules.unit (ring X)
abbrev dual (M : Modules.Mod X) := homSheaf M (scalars X)

abbrev eval (f : sections M (scalars X) U) (h : V ≤ U) : sec M V →ₗ[R X V] R X V :=
  atOpen f h

theorem eval_res (f : sections M (scalars X) U) (h : V ≤ U) (k : T ≤ V) (s : sec M V) :
    resR k (eval f h s) = eval f (k.trans h) (resM k s) :=
  natural f h k s

def rankOne (s : sec N U) (f : sections M (scalars X) U) : sections M N U := by
  refine ⟨fun i ↦ (eval f i.property).smulRight (resM i.property s),?_⟩
  intro V T h k a
  change resM k (eval f h a • resM h s) =
    eval f (k.trans h) (resM k a) • resM (k.trans h) s
  rw [res_smul,eval_res,res_comp]

theorem rankOne_apply (s : sec N U) (f : sections M (scalars X) U) (h : V ≤ U) (x : sec M V) :
    atOpen (rankOne s f) h x = eval f h x • resM h s := rfl

theorem rankOne_res (s : sec N U) (f : sections M (scalars X) U) (h : V ≤ U) :
    restrict h (rankOne s f) = rankOne (resM h s) (restrict h f) := by
  apply ext
  intro T k x
  change atOpen (rankOne s f) (k.trans h) x = _
  rw [rankOne_apply,rankOne_apply,res_comp]
  rfl

def tensorPair (M N : Modules.Mod X) (U : Opens X) :
    sec N U →ₗ[R X U] sections M (scalars X) U →ₗ[R X U] sections M N U where
  toFun s := {
    toFun f := rankOne s f
    map_add' f g := ext fun i x ↦ add_smul (eval f i x) (eval g i x) (resM i s)
    map_smul' r f := ext fun i x ↦ mul_smul (resR i r) (eval f i x) (resM i s) }
  map_add' s t := by
    apply LinearMap.ext
    intro f
    apply ext
    intro V i x
    change atOpen (rankOne (s+t) f) i x = atOpen (rankOne s f) i x + atOpen (rankOne t f) i x
    rw [rankOne_apply,rankOne_apply,rankOne_apply,res_add,smul_add]
  map_smul' r s := by
    apply LinearMap.ext
    intro f
    apply ext
    intro V i x
    change atOpen (rankOne (r • s) f) i x = resR i r • atOpen (rankOne s f) i x
    rw [rankOne_apply,rankOne_apply,res_smul,smul_comm]

def onTensor (M N : Modules.Mod X) (U : Opens X) :
    sec N U ⊗[R X U] sections M (scalars X) U →ₗ[R X U] sections M N U :=
  TensorProduct.lift (tensorPair M N U)

theorem onTensor_tmul (s : sec N U) (f : sections M (scalars X) U) :
    onTensor M N U (s ⊗ₜ[R X U] f) = rankOne s f := rfl

end ANNS.ChapterII.Ringed.InternalHom
