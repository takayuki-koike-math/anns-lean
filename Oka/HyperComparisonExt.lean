module

public import Oka.HyperComparisonUnit

/-! A test for equality of transformations out of a composite of two derived functors when its comparison is invertible. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 96000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
open DerivedCategory

variable [IsIso (Hyper.comparison F G)]

theorem comparison_ext {H : Plus C ⥤ Plus E}
    {u v : F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⟶ H}
    (h : ∀ K : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
          u.app (Plus.Q.obj K) =
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
          v.app (Plus.Q.obj K)) : u = v := by
  apply (cancel_epi (Hyper.comparison F G)).mp
  apply Functor.rightDerived_ext _ (F ⋙ G).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  change (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
    (Hyper.comparison F G).app (Plus.Q.obj K) ≫ u.app (Plus.Q.obj K) =
      (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (Hyper.comparison F G).app (Plus.Q.obj K) ≫ v.app (Plus.Q.obj K)
  rw [comparison_unit_assoc,comparison_unit_assoc]
  exact h K
end Oka.Grauert.Hyper.Exchange
