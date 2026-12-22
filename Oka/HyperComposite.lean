module

public import Oka.HyperModels
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift

/-! The canonical comparison of bounded-below right derived functors for a pair of additive functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]

def onComplex :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ (F ⋙ G).mapCochainComplexPlus :=
  Iso.refl _

def comparison : (F ⋙ G).rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.natTransOfIsRightDerivedFunctorComp (onComplex F G)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit

theorem comparison_component (I : CochainComplex.Plus C)
    (j : ∀ i, Injective (I.obj.X i))
    (h : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj I))) :
    IsIso ((comparison F G).app (DerivedCategory.Plus.Q.obj I)) :=
  Functor.isIso_natTransOfIsRightDerivedFunctorComp_app (onComplex F G)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit I
      (injective_unit (F ⋙ G) I j) (injective_unit F I j) h
end Oka.Grauert.Hyper
