module

public import ANNS.ChapterII.PointFiberEvaluation
public import ANNS.ChapterII.RingedReconstruct

/-! # ANNS II.3.98, II.3.107, II.3.110. The canonical morphism corresponding to a point of a complex locally ringed space. -/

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

variable (y : S.space)

def pt : onePoint ⟶ S.space.toTopCat := TopCat.ofHom ⟨fun _ ↦ y,continuous_const⟩

def onSections (U : Opens S.space) : Sections S.space U →+* C.ring ((Opens.map (pt y)).obj U) where
  toFun a := ⟨fun t ↦ S.value (U := U) ⟨y,t.property⟩ a,by
    intro t
    exact C.constant_mem _ (S.value (U := U) ⟨y,t.property⟩ a) (C.const _) t⟩
  map_add' a b := Subtype.ext (funext fun t ↦ map_add (S.value (U := U) ⟨y,t.property⟩) a b)
  map_mul' a b := Subtype.ext (funext fun t ↦ map_mul (S.value (U := U) ⟨y,t.property⟩) a b)
  map_one' := Subtype.ext (funext fun t ↦ map_one (S.value (U := U) ⟨y,t.property⟩))
  map_zero' := Subtype.ext (funext fun t ↦ map_zero (S.value (U := U) ⟨y,t.property⟩))

def pointPresheaf : C.lrs.toPresheafedSpace ⟶ S.space.toPresheafedSpace where
  base := pt y
  c := { app := fun U ↦ CommRingCat.ofHom (onSections y U.unop)
         naturality := by
           intro U V i
           ext a
           apply Subtype.ext
           funext t
           exact LocRingSpC.value_res (X := S) i.unop.le a ⟨y,t.property⟩ }

theorem eval_pointPresheaf (t : onePoint) (a : S.space.presheaf.stalk y) :
    C.eval t ((pointPresheaf y).stalkMap t a) = S.germValue y a := by
  obtain ⟨U,h,r,rfl⟩ := S.space.presheaf.exists_germ_eq a
  exact (congrArg (C.eval t) (PresheafedSpace.stalkMap_germ_apply (pointPresheaf y) U t h r)).trans
    (C.eval_germ _ t h (onSections y U r))

def ofPoint : C.object ⟶ S := by
  refine ⟨⟨pointPresheaf y,fun t ↦ ?_⟩,?_⟩
  · constructor
    intro a ha
    by_contra h
    exact (C.unit_iff t _).mp ha ((eval_pointPresheaf y t a).trans ((S.germValue_eq_zero y a).mpr h))
  · intro z
    apply Subtype.ext
    funext t
    exact (congrArg (S.value (U := ⊤) ⟨y,True.intro⟩) (constants_top S.space S.scalar z).symm).trans
      (S.value_const (U := ⊤) ⟨y,True.intro⟩ z)

theorem center_ofPoint : center (ofPoint y) = y := rfl

end ANNS.ChapterII.Ringed.PointFiber
