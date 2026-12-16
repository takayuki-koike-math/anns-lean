module

public import ANNS.ChapterII.RingedOrigin
public import ANNS.ChapterII.PointFiberReduction

/-! # ANNS II.3.98, II.3.107, II.3.110. Every complex-valued point induces the residue map, also on nonreduced locally ringed spaces. -/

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

abbrev objRing := f.val.toShHom
abbrev center : S.space := f.val.base ()

def pointEval : C.presheaf.stalk () ≃+* ℂ :=
  (globalScalar (X := C.lrs.toRingedSpace) ()).symm.trans
    (Origin.evalPoint ⊤ ⟨(),True.intro⟩)

theorem pointEval_eq (a : C.presheaf.stalk ()) : pointEval a = C.eval () a := by
  obtain ⟨r,rfl⟩ := (germ_point_bijective () C.presheaf).2 a
  refine Eq.trans ?_ (C.eval_germ ⊤ () True.intro r).symm
  change Origin.evalPoint ⊤ ⟨(),True.intro⟩ ((globalScalar (X := C.lrs.toRingedSpace) ()).symm
    (globalScalar (X := C.lrs.toRingedSpace) () r)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem eval_stalk (a : S.space.presheaf.stalk (center f)) :
    pointEval (f.val.stalkMap () a) = S.germValue (center f) a := by
  obtain ⟨U,hu,r,rfl⟩ := S.space.presheaf.exists_germ_eq a
  rw [pointEval_eq]
  refine (congrArg (C.eval ()) (PresheafedSpace.stalkMap_germ_apply f.val.toHom U () hu r)).trans ?_
  let y : (Opens.map f.val.base).obj U := ⟨(),hu⟩
  refine (C.eval_germ _ () hu (f.val.c.app (op U) r)).trans ?_
  exact (C.value_point y (f.val.c.app (op U) r)).symm.trans (LocRingSpC.remark_3_95 f y r)

theorem surj : Function.Surjective (PullbackStalk.sharp (objRing f) ()) := by
  intro b
  obtain ⟨a,ha⟩ := S.space.residue_surjective (center f) (S.residueEquiv (center f) (pointEval b))
  refine ⟨a,pointEval.injective ((eval_stalk f a).trans ?_)⟩
  change (S.residueEquiv (center f)).symm (S.space.residue (center f) a) = _
  rw [ha,RingEquiv.symm_apply_apply]

abbrev maximal := IsLocalRing.maximalIdeal (S.space.presheaf.stalk (center f))

theorem kernel : RingHom.ker (PullbackStalk.sharp (objRing f) ()) = maximal f := by
  ext a
  exact (RingHom.mem_ker).trans
    (((map_eq_zero_iff pointEval pointEval.injective).symm).trans
      ((iff_of_eq (congrArg (· = 0) (eval_stalk f a))).trans (S.germValue_eq_zero (center f) a)))

end ANNS.ChapterII.Ringed.PointFiber
