module

public import ANNS.ChapterII.InternalHomTensorIso
public import ANNS.ChapterII.InternalHomDualMap

/-! # ANNS II.3.103, II.3.108. The actual pairing between the tensor product and the structure sheaf. -/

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

def evalPair (M : Modules.Mod X) (U : Opens X) :
    sec M U →ₗ[R X U] sec (dual M) U →ₗ[R X U] R X U where
  toFun a := {
    toFun f := eval f le_rfl a
    map_add' _ _ := rfl
    map_smul' r f := by
      change resR (le_refl U) r • eval f le_rfl a = r • _
      rw [Atlas.idR] }
  map_add' a b := LinearMap.ext (fun f ↦ map_add (eval f le_rfl) a b)
  map_smul' r a := LinearMap.ext (fun f ↦ map_smul (eval f le_rfl) r a)

def tensorEval (M : Modules.Mod X) (U : Opens X) :
    sec M U ⊗[R X U] sec (dual M) U →ₗ[R X U] R X U :=
  TensorProduct.lift (evalPair M U)

theorem tensorEval_pure (a : sec M U) (f : sec (dual M) U) :
    tensorEval M U (a ⊗ₜ[R X U] f) = eval f le_rfl a := rfl

local instance (V : (Opens X)ᵒᵖ) : Module (X.presheaf.obj V) ((ring X).obj.obj V) :=
  inferInstanceAs (Module (R X V.unop) (R X V.unop))

def preEvaluation (M : Modules.Mod X) :
    ((underlying X).obj M ⊗ (underlying X).obj (dual M)) ⟶
    (underlying X).obj (scalars X) where
  app V := ModuleCat.ofHom (tensorEval M V.unop)
  naturality := by
    intro V W f
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    exact (eval_res b le_rfl f.unop.le a).symm

def evaluation (M : Modules.Mod X) : (Modules.tensor (dual M)).obj M ⟶ scalars X :=
  (sheafify X).map (preEvaluation M) ≫ (Twist.adj X).counit.app _

theorem evaluation_unit (M : Modules.Mod X) :
    (Twist.adj X).unit.app _ ≫ (underlying X).map (evaluation M) = preEvaluation M := by
  have he := (Twist.adj X).unit.naturality (preEvaluation M)
  rw [Functor.comp_map,Functor.id_map] at he
  rw [evaluation,Functor.map_comp,← Category.assoc]
  refine (congrArg (· ≫ (underlying X).map ((Twist.adj X).counit.app (scalars X))) he.symm).trans ?_
  rw [Category.assoc,(Twist.adj X).right_triangle_components (scalars X)]
  exact Category.comp_id (preEvaluation M)

end ANNS.ChapterII.Ringed.InternalHom
