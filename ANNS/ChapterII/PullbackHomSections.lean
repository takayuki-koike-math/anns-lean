module

public import ANNS.ChapterII.PullbackHomExt

/-! # ANNS II.3.99, II.3.103–108. Pull back local homomorphisms. Compatibility with restrictions, identities and composition. -/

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


def localMap (t : sec (homSheaf M N) U) :
    sec (homSheaf ((inverse f).obj M) ((inverse f).obj N)) (preimage f U) :=
  (comparison f M N).val.app (op (preimage f U)) (pullSection f _ U t)

theorem local_apply (k : V ≤ U) (t : sec (homSheaf M N) U) (a : sec M V) :
    atOpen (localMap f t) (FramePullback.le f k) (pullSection f M V a) =
      pullSection f N V (atOpen t k a) := comparison_open f k t a

theorem local_restrict (k : V ≤ U) (t : sec (homSheaf M N) U) :
    localMap f (resM k t) = resM (FramePullback.le f k) (localMap f t) := by
  rw [localMap,pullSection_res]
  exact PresheafOfModules.naturality_apply (comparison f M N).val
    (homOfLE (FramePullback.le f k)).op _

theorem local_hom (v : M ⟶ N) (U : Opens Y) :
    localMap f (ofHom v U) = ofHom ((inverse f).map v) (preimage f U) := by
  apply inverse_ext f
  intro V k a
  rw [local_apply f k]
  exact pullSection_natural f M v a

theorem local_id (M : Modules.Mod Y) (U : Opens Y) :
    localMap f (ofHom (𝟙 M) U) = ofHom (𝟙 ((inverse f).obj M)) (preimage f U) := by
  rw [local_hom,(inverse f).map_id]

theorem local_compose (s : sec (homSheaf M N) U) (t : sec (homSheaf N P) U) :
    localMap f (compose s t) = compose (localMap f s) (localMap f t) := by
  apply inverse_ext f
  intro V k a
  rw [local_apply f k,compose_apply,compose_apply,local_apply f k,local_apply f k]

theorem dual_open (k : V ≤ U) (u : sec (dual M) U) (a : sec M V) :
    eval ((onDual f M).val.app (op (preimage f U)) (pullSection f _ U u))
      (FramePullback.le f k) (pullSection f M V a) =
        FramePullback.ringMap f V (eval u k a) := by
  change (pullback_structure f).hom.val.app (op (preimage f V))
    (atOpen (localMap f (M := M) (N := scalars Y) u)
      (FramePullback.le f k) (pullSection f M V a)) = _
  rw [local_apply f k,scalar_apply]
  rfl

end ANNS.ChapterII.Ringed.PullbackHom
