module

public import ANNS.ChapterII.InternalHomPairing

/-! # ANNS II.3.103, II.3.108. Evaluation at one identifies Hom(R, M) with M for any target. -/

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

def valueOne (M : Modules.Mod X) (U : Opens X) :
    sections (scalars X) M U ≃ₗ[R X U] sec M U where
  toFun f := atOpen f le_rfl (1 : R X U)
  invFun s := rankOne s (ofHom (𝟙 (scalars X)) U)
  left_inv f := by
    apply ext
    intro V i x
    change R X V at x
    rw [rankOne_apply,natural]
    change (x : R X V) • atOpen f i (resR i (1 : R X U)) = atOpen f i x
    rw [map_one]
    exact (map_smul (atOpen f i) x (1 : R X V)).symm.trans (congrArg (atOpen f i) (mul_one x))
  right_inv s := by
    change (1 : R X U) • resM le_rfl s = s
    rw [Framing.resM_id,one_smul]
  map_add' _ _ := rfl
  map_smul' r f := by
    change resR le_rfl r • atOpen f le_rfl (1 : R X U) = r • _
    rw [Atlas.idR]

theorem valueOne_restrict (f : sections (scalars X) M U) (h : V ≤ U) :
    resM h (valueOne M U f) = valueOne M V (restrict h f) := by
  change resM h (atOpen f le_rfl (1 : R X U)) = atOpen f h (1 : R X V)
  rw [natural]
  exact congrArg (atOpen f h) (map_one (resR h))

def unitIso (M : Modules.Mod X) : homSheaf (scalars X) M ≅ M := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V ↦ (valueOne M V.unop).toModuleIso) ?_)
  intro U V i
  apply ConcreteCategory.hom_ext
  exact fun f ↦ (valueOne_restrict f i.unop.le).symm

def unitNatIso (X : RingedSpace.{u}) : functor (scalars X) ≅ 𝟭 _ :=
  NatIso.ofComponents unitIso (by
    intro M N f
    ext1
    ext1 U
    apply ConcreteCategory.hom_ext
    intro s
    rfl)

def dualScalars (X : RingedSpace.{u}) : dual (scalars X) ≅ scalars X :=
  unitIso (scalars X)

theorem dualScalars_apply (f : sec (dual (scalars X)) U) :
    (dualScalars X).hom.val.app (op U) f = eval f le_rfl (1 : R X U) := rfl

theorem unitIso_inv (s : sec M U) (h : V ≤ U) (r : R X V) :
    atOpen ((unitIso M).inv.val.app (op U) s) h r = r • resM h s := rfl

end ANNS.ChapterII.Ringed.InternalHom
