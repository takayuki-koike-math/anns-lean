module

public import Oka.HyperLeftHomology
public import Oka.HyperAbsoluteUnit

/-! The natural edge Hⁿ(RF A) ⟶ F(Hⁿ A) for a left exact additive functor, with an explicit formula on arbitrary cochain models. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C] [PreservesFiniteLimits F]
open DerivedCategory
variable (n : ℤ)

def onComplex (n : ℤ) :
    F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n ⟶
    CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F :=
  Functor.whiskerLeft (CochainComplex.Plus.ι C ⋙
    HomologicalComplex.shortComplexFunctor C (.up ℤ) n) (comparison F)

def before :
    (F.mapCochainComplexPlus ⋙ Plus.Q) ⋙ Plus.homologyFunctor D n ⟶
      Plus.Q ⋙ Plus.homologyFunctor C n ⋙ F :=
  Functor.whiskerLeft F.mapCochainComplexPlus (factorH D n).hom ≫
    onComplex F n ≫ Functor.whiskerRight (factorH C n).inv F

def edge : derivedH F n ⟶ Plus.homologyFunctor C n ⋙ F :=
  postDesc F _ _ (before F n)

@[reassoc]
theorem unit_edge (K : CochainComplex.Plus C) :
    (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (edge F n).app (Plus.Q.obj K) =
    (factorH D n).hom.app (F.mapCochainComplexPlus.obj K) ≫
      hom F (K.obj.sc n) ≫ F.map ((factorH C n).inv.app K) :=
  postDesc_app F _ _ (before F n) K

@[reassoc]
theorem edge_natural {A B : Plus C} (v : A ⟶ B) :
    (derivedH F n).map v ≫ (edge F n).app B =
      (edge F n).app A ≫ F.map ((Plus.homologyFunctor C n).map v) :=
  (edge F n).naturality v
end Oka.Grauert.Hyper.Exchange
