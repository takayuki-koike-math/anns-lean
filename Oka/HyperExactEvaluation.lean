module

public import Oka.HyperExactUnit

/-! An exact functor commutes naturally with cohomology on the bounded-below derived category. -/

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
variable [F.PreservesHomology]

def factorH (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor C n ≅
      CochainComplex.Plus.ι C ⋙ homologyFunctor C (.up ℤ) n :=
  Functor.isoWhiskerLeft (CochainComplex.Plus.ι C)
    (DerivedCategory.homologyFunctorFactors C n)

def exactAtModels (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ derivedH F n ≅
      DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  Functor.isoWhiskerRight (exactUnitIso F).symm (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.isoWhiskerLeft F.mapCochainComplexPlus (factorH D n) ≪≫
    homologyExact F n ≪≫
    Functor.isoWhiskerRight (factorH C n).symm F

def exactEvaluation (n : ℤ) :
    derivedH F n ≅ DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  (Localization.fullyFaithfulWhiskeringLeft DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) D).preimageIso (exactAtModels F n)
end Oka.Grauert.Hyper
