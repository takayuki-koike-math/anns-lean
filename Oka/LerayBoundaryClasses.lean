module

public import Oka.LerayBoundaryCycles

/-! Passing from the short-complex model of a class to the actual homology object in the derived functor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open HomologicalComplex CategoryTheory.Category
variable {C : Type*} [Category* C] [Abelian C]
variable {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex C c} {A : C}

theorem represent (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (x : A ⟶ K.X j) (h : x ≫ K.d j k = 0) :
    (K.sc' i j k).liftCycles x h ≫ (K.sc' i j k).homologyπ ≫
      (K.homologyIsoSc' i j k hi hk).inv =
    K.liftCycles x k hk h ≫ K.homologyπ j := by
  subst i k
  rw [homologyIsoSc'_eq_refl,Iso.refl_inv]
  erw [Category.comp_id]
  rfl

theorem represent_comp {B : C} (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (x : A ⟶ K.X j) (h : x ≫ K.d j k = 0) (a : B ⟶ A) :
    a ≫ (K.sc' i j k).liftCycles x h ≫ (K.sc' i j k).homologyπ ≫
      (K.homologyIsoSc' i j k hi hk).inv =
    K.liftCycles (a ≫ x) k hk (by rw [assoc,h,comp_zero]) ≫ K.homologyπ j := by
  rw [represent,← assoc]
  congr 1
  rw [← cancel_mono (K.iCycles j),assoc,liftCycles_i,liftCycles_i]
end Oka.Grauert.LerayBoundary
