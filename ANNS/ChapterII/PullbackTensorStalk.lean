module

public import ANNS.ChapterII.PullbackTensorMap

/-! # ANNS II.3.99, II.3.103–108. Distribute scalar extension over tensor products on stalks. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackTensor

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk PullbackStalk
open TensorHom
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N P Q : Modules.Mod Y} {U V W T : Opens Y} {x : X}


open TensorProduct.AlgebraTensorModule

def distribute (M N : Modules.Mod Y) (x : X) :
    stalk ((inverse f).obj ((Modules.tensor N).obj M)) x ≃ₗ[X.presheaf.stalk x]
      stalk (both f M N) x := by
  letI := algebra f x
  exact (linearEquiv f x ((Modules.tensor N).obj M)).symm ≪≫ₗ
    (tensorEquiv M N (atBase f x)).baseChange _ (X.presheaf.stalk x) _ _ ≪≫ₗ
    distribBaseChange _ (X.presheaf.stalk x) _ _ ≪≫ₗ
    TensorProduct.congr (linearEquiv f x M) (linearEquiv f x N) ≪≫ₗ
    (tensorEquiv _ _ x).symm

theorem distribute_one (hx : atBase f x ∈ U) (a : sec M U) (b : sec N U) :
    distribute f M N x (germ _ (show x ∈ preimage f U from hx)
      (pullSection f _ U (pureTensor a b))) =
      germ (both f M N) (show x ∈ preimage f U from hx)
        (pureTensor (pullSection f M U a) (pullSection f N U b)) := by
  let := algebra f x
  rw [← one_germ f x _ hx,distribute,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change (tensorEquiv _ _ x).symm (TensorProduct.congr (linearEquiv f x M)
    (linearEquiv f x N) (distribBaseChange _ _ _ _ ((1 : X.presheaf.stalk x)
      ⊗ₜ[Y.presheaf.stalk (atBase f x)]
        tensorEquiv M N (atBase f x) (germ _ hx (pureTensor a b))))) = _
  rw [tensorEquiv_pure,distribBaseChange_tmul,TensorProduct.congr_tmul]
  exact (congrArg (tensorEquiv _ _ x).symm (congrArg₂ (TensorProduct.tmul _)
    (one_germ f x M hx a) (one_germ f x N hx b))).trans
    (tensorEquiv_symm_pure _ _ _)

end ANNS.ChapterII.Ringed.PullbackTensor
