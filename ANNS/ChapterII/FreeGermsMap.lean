module

public import ANNS.ChapterII.StalkBasisFree
public import ANNS.ChapterII.FrameGermsAssembly

/-! # ANNS II.3.103, Stacks 01C6. The map from the actual coproduct on the slice determined by a family of sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

variable (p : FrameGerms.Data M U I)

def col (i : I) : unit (ringAt X U) ⟶ M.over U where
  val := {
    app V := ModuleCat.ofHom (LinearMap.toSpanSingleton (R X V.unop.left)
      (sec M V.unop.left) (resM V.unop.hom.le (p.v i)))
    naturality := by
      intro V W k
      apply ConcreteCategory.hom_ext
      intro a
      change R X V.unop.left at a
      change resR k.unop.left.le a • resM W.unop.hom.le (p.v i) =
        resM k.unop.left.le (a • resM V.unop.hom.le (p.v i))
      rw [res_smul,res_comp] }

def assemble : localFree U I ⟶ M.over U := Sigma.desc (col p)

theorem col_eq (i : I) : ιFree i ≫ assemble p = col p i := by
  unfold assemble
  erw [Sigma.ι_comp_desc]

abbrev coord (V : Over U) (i : I) :
    (localFree U I).val.obj (op V) →ₗ[R X V.left] R X V.left :=
  ((StalkBasis.proj U i).val.app (op V)).hom

abbrev gen (V : Over U) (i : I) :
    R X V.left →ₗ[R X V.left] (localFree U I).val.obj (op V) :=
  ((ιFree (R := ringAt X U) i).val.app (op V)).hom

abbrev combine (V : Over U) :
    (localFree U I).val.obj (op V) →ₗ[R X V.left] sec M V.left :=
  ((assemble p).val.app (op V)).hom

theorem combine_gen (V : Over U) (i : I) (a : R X V.left) :
    combine p V (gen V i a) = a • resM V.hom.le (p.v i) :=
  congrArg (fun g ↦ g.val.app (op V) a) (col_eq p i)

end ANNS.ChapterII.Ringed.FreeGerms
