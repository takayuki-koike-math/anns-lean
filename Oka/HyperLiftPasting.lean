module

public import Oka.HyperStrictSquare
public import Oka.HyperComparisonSlide

/-! Lifting the composite of two cochain maps to successive right derived functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 84000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
open DerivedCategory

variable {K : CochainComplex.Plus E} {U : CochainComplex.Plus D} {V : CochainComplex.Plus C}
variable (a : K ⟶ G.mapCochainComplexPlus.obj U) (b : U ⟶ F.mapCochainComplexPlus.obj V)
variable (c : K ⟶ (F ⋙ G).mapCochainComplexPlus.obj V)

theorem lift_paste (h : c = a ≫ G.mapCochainComplexPlus.map b) :
    lift (F ⋙ G) c ≫ (Hyper.comparison F G).app (Plus.Q.obj V) =
      lift G a ≫ G.rightDerivedFunctorPlus.map (lift F b) := by
  rw [lift_eq,lift_eq,lift_eq,assoc,comparison_unit,h,CategoryTheory.Functor.map_comp,
    assoc,assoc,compose_unit G b]
end Oka.Grauert.Hyper.Exchange
