module

public import ANNS.ChapterII.PullbackHomSections

/-! # ANNS II.3.99, II.3.103–108. Tensor–Hom comparison and biduality are preserved at the level of maps. -/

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


theorem local_rankOne (s : sec N U) (t : sec (dual M) U) :
    localMap f (M := M) (N := N) (rankOne s t) =
      rankOne (pullSection f N U s)
        ((onDual f M).val.app (op (preimage f U)) (pullSection f _ U t)) := by
  apply inverse_ext f (M := M)
  intro V k a
  rw [local_apply f k,rankOne_apply,rankOne_apply,dual_open f k,
    FramePullback.pullSection_smul,pullSection_res]

theorem rankOne_square (M N : Modules.Mod Y) :
    (inverse f).map ((InternalHom.pairing M).app N) ≫ comparison f M N =
      PullbackTensor.map f N (dual M) ≫ (tensorSecond ((inverse f).obj N)).map (onDual f M) ≫
        (InternalHom.pairing ((inverse f).obj M)).app ((inverse f).obj N) := by
  apply pull_tensor_ext f (M := N) (N := dual M)
  intro U a b
  change (comparison f M N).val.app (op (preimage f U))
      (((inverse f).map ((InternalHom.pairing M).app N)).val.app (op (preimage f U))
        (pullSection f _ U (pureTensor a b))) =
    ((InternalHom.pairing ((inverse f).obj M)).app ((inverse f).obj N)).val.app (op (preimage f U))
      (((tensorSecond ((inverse f).obj N)).map (onDual f M)).val.app (op (preimage f U))
        ((PullbackTensor.map f N (dual M)).val.app (op (preimage f U))
          (pullSection f _ U (pureTensor a b))))
  rw [← pullSection_natural,pairing_pure,map_pure,pureTensor_second,pairing_pure]
  exact local_rankOne f a b

theorem bidual_square (M : Modules.Mod Y) :
    (inverse f).map (bidual M) ≫ onDual f (dual M) =
      bidual ((inverse f).obj M) ≫ dualMap (onDual f M) := by
  apply pull_ext f
  intro U a
  apply inverse_ext f (M := dual M) (L := scalars X)
  intro V k t
  change eval ((onDual f (dual M)).val.app (op (preimage f U))
      (((inverse f).map (bidual M)).val.app (op (preimage f U)) (pullSection f _ U a)))
        (FramePullback.le f k) (pullSection f (dual M) V t) =
    eval ((dualMap (onDual f M)).val.app (op (preimage f U))
      ((bidual ((inverse f).obj M)).val.app (op (preimage f U)) (pullSection f _ U a)))
        (FramePullback.le f k) (pullSection f _ V t)
  rw [← pullSection_natural,dual_open f k,bidual_apply,dualMap_apply,bidual_apply,
    ← pullSection_res f M k,dual_eval]

end ANNS.ChapterII.Ringed.PullbackHom
