module

public import ANNS.ChapterII.InternalHomEvaluation

/-! # ANNS II.3.103, II.3.108. The canonical natural map into the sheaf double dual. -/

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


attribute [local instance] sectionModule

def evalSection (s : sec M U) : sections (dual M) (scalars X) U := by
  refine ⟨fun i ↦ evalPair M i.val (resM i.property s),?_⟩
  intro V T h k f
  change resR k (eval f le_rfl (resM h s)) = eval f k (resM (k.trans h) s)
  rw [eval_res,res_comp]

def evalLinear (M : Modules.Mod X) (U : Opens X) :
    sec M U →ₗ[R X U] sections (dual M) (scalars X) U where
  toFun := evalSection
  map_add' a b := by
    apply ext
    intro V i f
    change eval f le_rfl (resM i (a+b)) =
      eval f le_rfl (resM i a) + eval f le_rfl (resM i b)
    rw [res_add,map_add]
  map_smul' r a := by
    apply ext
    intro V i f
    change eval f le_rfl (resM i (r • a)) = resR i r • eval f le_rfl (resM i a)
    rw [res_smul,map_smul]

def bidual (M : Modules.Mod X) : M ⟶ dual (dual M) where
  val := {
    app U := ModuleCat.ofHom (evalLinear M U.unop)
    naturality := by
      intro U V h
      apply ConcreteCategory.hom_ext
      intro s
      apply ext
      intro T k f
      exact congrArg (eval f le_rfl) (res_comp k h.unop.le s) }

theorem bidual_apply (s : sec M U) (i : T ≤ U) (f : sec (dual M) T) :
    eval ((bidual M).val.app (op U) s) i f = eval f le_rfl (resM i s) := rfl

theorem bidual_natural (v : M ⟶ N) :
    v ≫ bidual N = bidual M ≫ dualMap (dualMap v) := by
  ext1
  ext1 U
  apply ConcreteCategory.hom_ext
  intro s
  apply ext
  intro T h f
  exact congrArg (eval f le_rfl) (PresheafOfModules.naturality_apply v.val (homOfLE h).op s).symm

end ANNS.ChapterII.Ringed.InternalHom
