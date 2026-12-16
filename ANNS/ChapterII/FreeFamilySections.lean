module

public import ANNS.ChapterII.FreeGermsLocal

/-! # ANNS II.3.103, Stacks 01C6. Identify maps on a free restriction with section families on the given open. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Family

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}


def sectionEquiv (M : Modules.Mod X) (U : Opens X) :
    (M.over U).sections ≃ sec M U where
  toFun s := s.val (op (Over.mk (𝟙 U)))
  invFun a := ⟨fun V ↦ resM V.unop.hom.le a,fun k ↦ res_comp k.unop.left.le _ a⟩
  left_inv s := by
    apply Subtype.ext
    funext V
    let k : V.unop ⟶ Over.mk (𝟙 U) := Over.homMk V.unop.hom
    exact s.property k.op
  right_inv a := Framing.resM_id a

def equiv (M : Modules.Mod X) (U : Opens X) (I : Type u) :
    (localFree U I ⟶ M.over U) ≃ (I → sec M U) :=
  (M.over U).freeHomEquiv.trans (Equiv.piCongrRight (fun _ ↦ sectionEquiv M U))

variable (g : localFree U I ⟶ M.over U)

def family (i : I) : sec M U := equiv M U I g i

abbrev applyAt (V : Over U) :
    (localFree U I).val.obj (op V) →ₗ[R X V.left] sec M V.left := (g.val.app (op V)).hom

theorem applyAt_gen (V : Over U) (i : I) (a : R X V.left) :
    applyAt g V (gen V i a) = a • resM V.hom.le (family g i) := by
  have he : applyAt g V (gen V i 1) = resM V.hom.le (family g i) := by
    let k : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom
    exact (((M.over U).freeHomEquiv g i).property k.op).symm
  rw [← he,← map_smul,← map_smul,smul_eq_mul,mul_one]

theorem applyAt_natural {W V : Over U} (k : W ⟶ V) (a : (localFree U I).val.obj (op V)) :
    applyAt g W ((localFree U I).val.map k.op a) = resM k.left.le (applyAt g V a) :=
  PresheafOfModules.naturality_apply g.val k.op a

end ANNS.ChapterII.Ringed.FreeGerms.Family
