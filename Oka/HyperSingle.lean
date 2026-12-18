module

public import Oka.HyperModels

/-! On a complex concentrated in degree zero, bounded-below derived cohomology recovers each ordinary right derived functor. -/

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

abbrev resolution (I : InjectiveResolution X) : CochainComplex.Plus C :=
  ⟨I.cochainComplex,0,inferInstance⟩

def resolutionIso (I : InjectiveResolution X) :
    (DerivedCategory.Plus.singleFunctor C 0).obj X ≅ DerivedCategory.Plus.Q.obj (resolution I) :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.singleFunctorIsoCompQ C 0).app X ≪≫ asIso (DerivedCategory.Q.map I.ι'))

def singleIsoOf (I : InjectiveResolution X) (q : ℕ) :
    (derivedH F q).obj ((DerivedCategory.Plus.singleFunctor C 0).obj X) ≅
      (F.rightDerived q).obj X :=
  compute F _ (resolution I) (fun n => inferInstanceAs (Injective (I.cochainComplex.X n)))
      (resolutionIso I) q ≪≫
    homologyExtendIso F I.cocomplex q ≪≫ (I.isoRightDerivedObj F q).symm

def singleIso (X : C) (q : ℕ) :
    (derivedH F q).obj ((DerivedCategory.Plus.singleFunctor C 0).obj X) ≅
      (F.rightDerived q).obj X :=
  singleIsoOf F (injectiveResolution X) q
end Oka.Grauert.Hyper
