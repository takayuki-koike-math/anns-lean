module

public import Oka.HyperPastedSquare
public import Oka.HyperComparisonSlide
public import Oka.HyperExchangeSlide

/-! The two-step comparison, calculated at the derived unit. The formula is expressed using only the ordinary pasted square. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 144000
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
variable {A : Type u₃} [Category.{v₃} A] [Abelian A]
variable {B : Type u₄} [Category.{v₄} B] [Abelian B]
variable [HasDerivedCategory.{w₃} A] [HasDerivedCategory.{w₄} B]
variable [EnoughInjectives A] [EnoughInjectives B]
variable {L : A ⥤ S} {H : A ⥤ B} {R : B ⥤ C}
variable [L.Additive] [H.Additive] [R.Additive]
variable [IsIso (Hyper.comparison L G)] [IsIso (Hyper.comparison H R)]
variable (w : L ⋙ G ≅ H ⋙ R) (r : (L ⋙ J) ⋙ F ≅ H ⋙ (R ⋙ P))

def doubleExchange :
    (L ⋙ J).rightDerivedFunctorPlus ⋙ F.rightDerivedFunctorPlus ⟶
      H.rightDerivedFunctorPlus ⋙ R.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus :=
  Functor.whiskerRight (Hyper.comparison L J) F.rightDerivedFunctorPlus ≫
    Functor.whiskerLeft L.rightDerivedFunctorPlus (exchangeIso z).hom ≫
      Functor.whiskerRight (exchangeIso w).hom P.rightDerivedFunctorPlus

theorem doubleExchange_app (U : Plus A) :
    (doubleExchange z w).app U =
      F.rightDerivedFunctorPlus.map ((Hyper.comparison L J).app U) ≫
        (exchangeIso z).hom.app (L.rightDerivedFunctorPlus.obj U) ≫
          P.rightDerivedFunctorPlus.map ((exchangeIso w).hom.app U) := rfl

theorem doubleExchange_unit (e : Pastes z w r) (K : CochainComplex.Plus A) :
    F.rightDerivedFunctorPlusUnit.app ((L ⋙ J).mapCochainComplexPlus.obj K) ≫
      F.rightDerivedFunctorPlus.map ((L ⋙ J).rightDerivedFunctorPlusUnit.app K) ≫
        (doubleExchange z w).app (Plus.Q.obj K) =
    Plus.Q.map (r.hom.mapCochainComplexPlus.app K) ≫
      P.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj (H.mapCochainComplexPlus.obj K)) ≫
        P.rightDerivedFunctorPlus.map (R.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj K) ≫
          R.rightDerivedFunctorPlus.map (H.rightDerivedFunctorPlusUnit.app K)) := by
  rw [doubleExchange_app,← F.rightDerivedFunctorPlus.map_comp_assoc,comparison_unit]
  erw [exchange_slide z (L.mapCochainComplexPlus.obj K)
    (L.rightDerivedFunctorPlusUnit.app K) ((exchangeIso w).hom.app _),exchange_unit,
    compose_unit P (w.hom.mapCochainComplexPlus.app K),Pastes.onDerived z w r e K,assoc]
  rfl
end Oka.Grauert.Hyper.Exchange
