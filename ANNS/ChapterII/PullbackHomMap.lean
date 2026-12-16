module

public import ANNS.ChapterII.PullbackTensorCompare
public import ANNS.ChapterII.TensorHomAdjunction

/-! # ANNS II.3.99, II.3.103–108. The canonical comparison with internal Hom, defined without local freeness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PullbackHom

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk PullbackStalk
open TensorHom InternalHom PullbackTensor
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N P Q : Modules.Mod Y} {U V W T : Opens Y} {x : X}


theorem inv_pure (a : sec M U) (b : sec N U) :
    (PullbackTensor.iso f M N).inv.val.app (op (preimage f U))
        (pureTensor (pullSection f M U a) (pullSection f N U b)) =
      pullSection f _ U (pureTensor a b) := by
  rw [← map_pure]
  exact congrArg (fun g ↦ g.val.app (op (preimage f U)) (pullSection f _ U (pureTensor a b)))
    (PullbackTensor.iso f M N).hom_inv_id

def comparison (M N : Modules.Mod Y) :
    (inverse f).obj (homSheaf M N) ⟶ homSheaf ((inverse f).obj M) ((inverse f).obj N) :=
  TensorHom.curry ((PullbackTensor.iso f (homSheaf M N) M).inv ≫
    (inverse f).map (evaluate M N))

theorem comparison_eval (u : sec (homSheaf M N) U) (a : sec M U) :
    atOpen ((comparison f M N).val.app (op (preimage f U))
      (pullSection f (homSheaf M N) U u)) le_rfl (pullSection f M U a) =
        pullSection f N U (atOpen u le_rfl a) := by
  rw [comparison,TensorHom.curry_apply,Framing.resM_id]
  change ((inverse f).map (evaluate M N)).val.app (op (preimage f U))
    ((PullbackTensor.iso f (homSheaf M N) M).inv.val.app (op (preimage f U))
      (pureTensor (pullSection f _ U u) (pullSection f _ U a))) = _
  rw [inv_pure,← pullSection_natural,evaluate_apply]

end ANNS.ChapterII.Ringed.PullbackHom
