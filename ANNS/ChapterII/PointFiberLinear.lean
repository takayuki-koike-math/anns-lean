module

public import ANNS.ChapterII.PointFiberAt
public import ANNS.ChapterII.PointFiberScalars

/-! # ANNS II.3.98, II.3.107, II.3.110. Scalar action by values and the canonical complex-linear comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates PullbackStalk
open Origin (C onePoint)
open scoped TensorProduct
variable {S : LocRingSpC} (f : C.object ⟶ S)


local instance : Subsingleton C.object.space.toRingedSpace := inferInstanceAs (Subsingleton Unit)

variable (M : Modules.Mod S.space.toRingedSpace)

theorem fiber_smul (a : S.space.presheaf.stalk (center f)) (z : fiber S (center f) M) :
    fiberEquiv f M (a • z) = C.scalar (S.germValue (center f) a) • fiberEquiv f M z := by
  apply quotientEquiv_smul (objRing f) () M (maximal f) (surj f) (kernel f)
  apply pointEval.injective
  refine (eval_stalk f a).trans ?_
  rw [pointEval_eq]
  exact (C.eval_germ ⊤ () True.intro (C.scalar _)).symm

abbrev constantsGerm (S : LocRingSpC) (y : S.space) : ℂ →+* S.space.presheaf.stalk y :=
  (S.space.presheaf.germ ⊤ y True.intro).hom.comp S.scalar

theorem constantsGerm_apply (S : LocRingSpC) (y : S.space) (c : ℂ) :
    S.germValue y (constantsGerm S y c) = c :=
  (S.residueEquiv y).symm_apply_apply c

abbrev onFiber : Module ℂ (fiber S (center f) M) :=
  Module.compHom _ (constantsGerm S (center f))

abbrev onPoint : Module ℂ (sec ((inverse (objRing f)).obj M) ⊤) :=
  Module.compHom (sec ((inverse (objRing f)).obj M) ⊤) C.scalar

def fiberLinearEquiv :
    letI := onFiber f M
    letI := onPoint f M
    fiber S (center f) M ≃ₗ[ℂ] sec ((inverse (objRing f)).obj M) ⊤ :=
  letI := onFiber f M
  letI := onPoint f M
  { fiberEquiv f M with
    map_smul' := fun c z ↦ by
      change fiberEquiv f M ((constantsGerm S (center f) c) • z) =
        C.scalar c • fiberEquiv f M z
      rw [fiber_smul,constantsGerm_apply] }

end ANNS.ChapterII.Ringed.PointFiber
