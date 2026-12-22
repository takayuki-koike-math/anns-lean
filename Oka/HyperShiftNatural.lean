module

public import Oka.HyperShift
public import Oka.HyperSingleNatural

/-! The shifted single-object comparison is a natural isomorphism of functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 159000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory

def shiftComparison (r q n : ℤ) (e : r+q = n) :
    derivedH F n ≅ shiftFunctor (Plus C) r ⋙ derivedH F q :=
  Functor.isoWhiskerLeft F.rightDerivedFunctorPlus
      ((Plus.homologyFunctor D 0).shiftIso r q n e).symm ≪≫
    Functor.isoWhiskerRight (F.rightDerivedFunctorPlus.commShiftIso r).symm
      (Plus.homologyFunctor D q)

def singleComparisonAt (r n : ℤ) (q : ℕ) (e : r+q = n) :
    Plus.singleFunctor C r ⋙ derivedH F n ≅ F.rightDerived q :=
  Functor.isoWhiskerLeft (Plus.singleFunctor C r) (shiftComparison F r q n e) ≪≫
    Functor.isoWhiskerRight ((Plus.singleFunctors C).shiftIso r 0 r (add_zero r)) (derivedH F q) ≪≫
      singleComparison F q

theorem shifted_app (X : C) (r n : ℤ) (q : ℕ) (e : r+q = n) :
    (singleComparisonAt F r n q e).app X = singleAt F X r n q e := by
  unfold singleAt
  rw [← comparison_app]
  ext
  rfl
end Oka.Grauert.Hyper
