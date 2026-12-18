module

public import Oka.HyperExchangeIso

/-! Moving a morphism through the comparison of two composites relative to their derived units. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 101000
universe v u v' u' v₁ u₁ v₂ u₂ w w' w₁ w₂ v₃ u₃ v₄ u₄ w₃ w₄
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {S : Type u₁} [Category.{v₁} S] [Abelian S]
variable {T : Type u₂} [Category.{v₂} T] [Abelian T]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
variable [HasDerivedCategory.{w₁} S] [HasDerivedCategory.{w₂} T]
variable [EnoughInjectives C] [EnoughInjectives S] [EnoughInjectives T]
variable {J : S ⥤ T} {F : T ⥤ D} {G : S ⥤ C} {P : C ⥤ D}
variable [J.Additive] [F.Additive] [G.Additive] [P.Additive]
variable [IsIso (Hyper.comparison J F)] [IsIso (Hyper.comparison G P)]
open DerivedCategory
variable (z : J ⋙ F ≅ G ⋙ P)

@[reassoc]
theorem exchange_naturality {U V : Plus S} (a : U ⟶ V) :
    F.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlus.map a) ≫
      (exchangeIso z).hom.app V =
    (exchangeIso z).hom.app U ≫ P.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlus.map a) :=
  (exchangeIso z).hom.naturality a

theorem exchange_slide (K : CochainComplex.Plus S) {U : Plus S} {V : Plus C}
    (a : Plus.Q.obj K ⟶ U) (b : G.rightDerivedFunctorPlus.obj U ⟶ V) :
    F.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
      F.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K ≫
        J.rightDerivedFunctorPlus.map a) ≫
      (exchangeIso z).hom.app U ≫ P.rightDerivedFunctorPlus.map b =
    Plus.Q.map (z.hom.mapCochainComplexPlus.app K) ≫
      P.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) ≫
        P.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnit.app K ≫
          G.rightDerivedFunctorPlus.map a ≫ b) := by
  rw [F.rightDerivedFunctorPlus.map_comp,assoc,exchange_naturality_assoc,exchange_unit_assoc,
    P.rightDerivedFunctorPlus.map_comp,P.rightDerivedFunctorPlus.map_comp]
end Oka.Grauert.Hyper.Exchange
