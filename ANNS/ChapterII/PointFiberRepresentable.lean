module

public import ANNS.ChapterII.PointFiberConstruction

/-! # ANNS II.3.98, II.3.107, II.3.110. Complex-valued points represent the underlying set, naturally in the space. -/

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

theorem ofPoint_center : ofPoint (center f) = f := by
  apply Subtype.ext
  refine LocallyRingedSpace.Hom.ext ?_ ?_
  · exact TopCat.ext (fun t ↦ congrArg f.val.base (Subsingleton.elim () t))
  · apply heq_of_eq
    ext U a
    apply Subtype.ext
    funext t
    exact (LocRingSpC.remark_3_95 f (V := U) t a).symm.trans
      (C.value_point t (f.val.c.app (op U) a))

def points (S : LocRingSpC) : (C.object ⟶ S) ≃ S.space where
  toFun := center
  invFun := ofPoint
  left_inv := ofPoint_center
  right_inv := center_ofPoint

theorem points_natural {T : LocRingSpC} (g : S ⟶ T) :
    points T (f ≫ g) = g.val.base (points S f) := rfl

theorem ofPoint_comp {T : LocRingSpC} (g : S ⟶ T) (y : S.space) :
    ofPoint y ≫ g = ofPoint (S := T) (g.val.base y) :=
  (ofPoint_center (ofPoint y ≫ g)).symm

theorem origin_eq {Ω : Opens ℂ} (x : Ω) :
    ofPoint (S := (Functions.holomorphic Ω).object) x = Origin.pointMap x :=
  ofPoint_center (Origin.pointMap x)

end ANNS.ChapterII.Ringed.PointFiber
