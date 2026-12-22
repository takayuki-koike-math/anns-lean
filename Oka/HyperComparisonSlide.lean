module

public import Oka.HyperComparisonExt

/-! Derived unit formulas before and after a comparison, with arbitrary arrows out of cochain models. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 87200
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
open DerivedCategory

theorem comparison_slide (K : CochainComplex.Plus C) {U : Plus C} (a : Plus.Q.obj K ⟶ U) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (F ⋙ G).rightDerivedFunctorPlus.map a ≫ (Hyper.comparison F G).app U =
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K ≫
        F.rightDerivedFunctorPlus.map a) := by
  rw [(Hyper.comparison F G).naturality,comparison_unit_assoc,
    G.rightDerivedFunctorPlus.map_comp]
  rfl

omit [EnoughInjectives D] in
theorem compose_unit {K L : CochainComplex.Plus C} {V : Plus C}
    (a : K ⟶ L) (b : Plus.Q.obj L ⟶ V) :
    F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (Plus.Q.map a ≫ b) =
    Plus.Q.map (F.mapCochainComplexPlus.map a) ≫
      F.rightDerivedFunctorPlusUnit.app L ≫ F.rightDerivedFunctorPlus.map b := by
  rw [F.rightDerivedFunctorPlus.map_comp,← assoc]
  exact congrArg (fun u => u ≫ F.rightDerivedFunctorPlus.map b)
    (F.rightDerivedFunctorPlusUnit.naturality a).symm |>.trans (assoc _ _ _)
end Oka.Grauert.Hyper.Exchange
