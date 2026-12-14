module

public import ANNS.ChapterI.MVExact

/-! # Degree one for a cover with connected intersection
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial Classical
universe u v w

namespace ANNS.MayerVietoris

variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
  {X : SSet.{u}} (R : C) (A B : X.Subcomplex)

theorem homology_one_zero
    (ha : IsZero ((chains R A).homology 1)) (hb : IsZero ((chains R B).homology 1))
    (hm : Mono (homologyMap (fstIn R A B) 0)) :
    IsZero ((chains R (A ⊔ B)).homology 1) := by
  let D := connect R A B 0
  have hi : Mono D := (shortExact R A B).mono_δ 1 0 rfl (middle_zero R A B 1 ha hb)
  have ht : D ≫ homologyMap (fstIn R A B) 0 = 0 := by
    have h : (sequence R A B).f ≫ biprod.fst = fstIn R A B := biprod.lift_fst _ _
    rw [← h,homologyMap_comp,← Category.assoc]
    exact (by rw [show D ≫ homologyMap (sequence R A B).f 0 = 0 from
      (shortExact R A B).δ_comp 1 0 rfl,zero_comp])
  have hd : D = 0 := (cancel_mono _).mp (by rw [ht,zero_comp])
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono D).mp
  rw [Category.id_comp,zero_comp,hd]

end ANNS.MayerVietoris
