module

public import Oka.HyperLowerBound

/-! All cohomological shifts of the comparison between classical and bounded-below derived functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]

def changeDegree (M : DerivedCategory.Plus C) (r q n : ℤ) (e : r + q = n) :
    (derivedH F n).obj M ≅ (derivedH F q).obj (M⟦r⟧) :=
  ((DerivedCategory.Plus.homologyFunctor D 0).shiftIso r q n e).symm.app
      (F.rightDerivedFunctorPlus.obj M) ≪≫
    (DerivedCategory.Plus.homologyFunctor D q).mapIso
      ((F.rightDerivedFunctorPlus.commShiftIso r).symm.app M)

def singleAt (X : C) (r n : ℤ) (q : ℕ) (e : r + q = n) :
    (derivedH F n).obj ((DerivedCategory.Plus.singleFunctor C r).obj X) ≅
      (F.rightDerived q).obj X :=
  changeDegree F _ r q n e ≪≫
    (derivedH F q).mapIso (((DerivedCategory.Plus.singleFunctors C).shiftIso r 0 r
      (add_zero r)).app X) ≪≫ singleIso F X q

def singleNonnegative (X : C) (r n : ℤ) (e : r ≤ n) :
    (derivedH F n).obj ((DerivedCategory.Plus.singleFunctor C r).obj X) ≅
      (F.rightDerived (n-r).toNat).obj X :=
  singleAt F X r n _ (by omega)
end Oka.Grauert.Hyper
