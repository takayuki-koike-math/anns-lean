module

public import ANNS.ChapterI.CircleWinding
public import ANNS.ChapterI.HurewiczNaturality

/-! # ANNS I.7.17(i) — the winding isomorphism on actual H₁
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.Spheres

open ANNS.AlgebraicTopology CategoryTheory.Limits Metric


def windingAb : Group.Abelianization (Pi1 Circle 1) ≃* Multiplicative ℤ where
  toFun := Group.Abelianization.lift windingIso.toMonoidHom
  invFun a := Group.Abelianization.of (windingIso.symm a)
  left_inv := by
    intro g
    obtain ⟨h,rfl⟩ := Group.Abelianization.surjective_of _ g
    exact congrArg Group.Abelianization.of (windingIso.symm_apply_apply h)
  right_inv := fun a ↦ windingIso.apply_symm_apply a
  map_mul' := map_mul _

def untag {A B : Type*} [AddGroup A] [AddGroup B]
    (e : Multiplicative A ≃* Multiplicative B) : A ≃+ B :=
  { toFun := fun x ↦ (e (Multiplicative.ofAdd x)).toAdd
    invFun := fun n ↦ (e.symm (Multiplicative.ofAdd n)).toAdd
    left_inv := fun x ↦ congrArg Multiplicative.toAdd (e.symm_apply_apply (Multiplicative.ofAdd x))
    right_inv := fun n ↦ congrArg Multiplicative.toAdd (e.apply_symm_apply (Multiplicative.ofAdd n))
    map_add' := fun x y ↦ congrArg Multiplicative.toAdd (map_mul e (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)) }

def circleH1 : IntegralSingularHomology Circle 1 ≃+ ℤ :=
  untag ((Hurewicz.abelianizationEquiv (1 : Circle)).symm.trans windingAb)

theorem circleH1_winding (a : Pi1 Circle 1) :
    circleH1 (Hurewicz.map (1 : Circle) a).toAdd = winding a := by
  change (windingAb ((Hurewicz.abelianizationEquiv (1 : Circle)).symm
    (Hurewicz.map (1 : Circle) a))).toAdd = _
  rw [← Hurewicz.abelianizationEquiv_of,MulEquiv.symm_apply_apply]
  rfl

end ANNS.Spheres
