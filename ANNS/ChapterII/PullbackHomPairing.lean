module

public import ANNS.ChapterII.PullbackHomDual
public import ANNS.ChapterII.StalkHomPairing

/-! # ANNS II.3.99, II.3.103–108. The comparison respects evaluation, including the original order of the dual pairing. -/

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


theorem evaluation_square (M : Modules.Mod Y) :
    (inverse f).map (evaluation M) ≫ (pullback_structure f).hom =
      PullbackTensor.map f M (dual M) ≫
        (tensorSecond ((inverse f).obj M)).map (onDual f M) ≫ evaluation ((inverse f).obj M) := by
  apply pull_tensor_ext f (M := M) (N := dual M)
  intro U a b
  change (pullback_structure f).hom.val.app (op (preimage f U))
      (((inverse f).map (evaluation M)).val.app (op (preimage f U))
        (pullSection f _ U (pureTensor a b))) =
    (evaluation ((inverse f).obj M)).val.app (op (preimage f U))
      (((tensorSecond ((inverse f).obj M)).map (onDual f M)).val.app (op (preimage f U))
        ((PullbackTensor.map f M (dual M)).val.app (op (preimage f U))
          (pullSection f _ U (pureTensor a b))))
  rw [← pullSection_natural,StalkHom.evaluation_section,scalar_apply,map_pure,
    pureTensor_second,StalkHom.evaluation_section,dual_eval]

theorem hom_evaluation_square (M N : Modules.Mod Y) :
    (inverse f).map (evaluate M N) = PullbackTensor.map f (homSheaf M N) M ≫
      (Modules.tensor ((inverse f).obj M)).map (comparison f M N) ≫
       evaluate ((inverse f).obj M) ((inverse f).obj N) := by
  rw [evaluate_curry,comparison,uncurry_curry]
  exact (Iso.hom_inv_id_assoc (PullbackTensor.iso f (homSheaf M N) M)
    ((inverse f).map (evaluate M N))).symm

end ANNS.ChapterII.Ringed.PullbackHom
