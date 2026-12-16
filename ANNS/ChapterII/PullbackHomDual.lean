module

public import ANNS.ChapterII.PullbackHomNatural

/-! # ANNS II.3.99, II.3.103–108. Extension of scalars for duals and its evaluation formula. -/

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


theorem scalar_apply (r : R Y U) :
    (pullback_structure f).hom.val.app (op (preimage f U)) (pullSection f (scalars Y) U r) =
      FramePullback.ringMap f U r := by
  have h : (proposition_3_99_ii f).homEquiv (scalars Y) (scalars X)
      (pullback_structure f).hom = SheafOfModules.unitToPushforwardObjUnit (mapRing f) :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun g ↦ g.val.app (op U) r) h

def onDual (M : Modules.Mod Y) :
    (inverse f).obj (dual M) ⟶ dual ((inverse f).obj M) :=
  comparison f M (scalars Y) ≫ post ((inverse f).obj M) (pullback_structure f).hom

def dualIso (h : FiniteLocallyFree M) :
    (inverse f).obj (dual M) ≅ dual ((inverse f).obj M) :=
  iso f h (scalars Y) ≪≫ (InternalHom.functor ((inverse f).obj M)).mapIso (pullback_structure f)

theorem dual_eval (u : sec (dual M) U) (a : sec M U) :
    eval ((onDual f M).val.app (op (preimage f U)) (pullSection f _ U u)) le_rfl
      (pullSection f M U a) = FramePullback.ringMap f U (eval u le_rfl a) := by
  change (pullback_structure f).hom.val.app (op (preimage f U))
    (atOpen ((comparison f M (scalars Y)).val.app (op (preimage f U))
      (pullSection f (homSheaf M (scalars Y)) U u)) le_rfl (pullSection f M U a)) = _
  rw [comparison_eval,scalar_apply]
  rfl

theorem dual_natural (u : M ⟶ N) :
    (inverse f).map (dualMap u) ≫ onDual f M =
      onDual f N ≫ dualMap ((inverse f).map u) := by
  rw [onDual,onDual,dualMap,dualMap,← Category.assoc,natural_pre,
    Category.assoc,pre_post,Category.assoc]

end ANNS.ChapterII.Ringed.PullbackHom
