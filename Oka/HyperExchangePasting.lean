module

public import Oka.HyperDoubleExchange

/-! The comparison used in the exchange map is compatible with pasting, as an equality of natural transformations on bounded-below derived categories. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 124000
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
variable [IsIso (Hyper.comparison (L ⋙ J) F)] [IsIso (Hyper.comparison H (R ⋙ P))]

def singleExchange :
    (L ⋙ J).rightDerivedFunctorPlus ⋙ F.rightDerivedFunctorPlus ⟶
      H.rightDerivedFunctorPlus ⋙ R.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus :=
  (exchangeIso r).hom ≫
    Functor.whiskerLeft H.rightDerivedFunctorPlus (Hyper.comparison R P)

omit [HasDerivedCategory S] [EnoughInjectives S] [IsIso (Hyper.comparison H R)] in
theorem singleExchange_unit (K : CochainComplex.Plus A) :
    F.rightDerivedFunctorPlusUnit.app ((L ⋙ J).mapCochainComplexPlus.obj K) ≫
      F.rightDerivedFunctorPlus.map ((L ⋙ J).rightDerivedFunctorPlusUnit.app K) ≫
        (singleExchange r).app (Plus.Q.obj K) =
    Plus.Q.map (r.hom.mapCochainComplexPlus.app K) ≫
      P.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj (H.mapCochainComplexPlus.obj K)) ≫
        P.rightDerivedFunctorPlus.map (R.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj K) ≫
          R.rightDerivedFunctorPlus.map (H.rightDerivedFunctorPlusUnit.app K)) := by
  change _ ≫ _ ≫ (exchangeIso r).hom.app _ ≫ (Hyper.comparison R P).app _ = _
  rw [exchange_unit_assoc]
  erw [comparison_slide R P _ (H.rightDerivedFunctorPlusUnit.app K)]

theorem exchange_pasting (e : Pastes z w r) :
    singleExchange r = doubleExchange z w := by
  apply comparison_ext (L ⋙ J) F
  intro K
  exact (singleExchange_unit r K).trans (doubleExchange_unit z w r e K).symm

theorem exchange_pasting_app (e : Pastes z w r) (U : Plus A) :
    (exchangeIso r).hom.app U ≫ (Hyper.comparison R P).app (H.rightDerivedFunctorPlus.obj U) =
      F.rightDerivedFunctorPlus.map ((Hyper.comparison L J).app U) ≫
        (exchangeIso z).hom.app (L.rightDerivedFunctorPlus.obj U) ≫
          P.rightDerivedFunctorPlus.map ((exchangeIso w).hom.app U) :=
  congrArg (fun v => v.app U) (exchange_pasting z w r e)
end Oka.Grauert.Hyper.Exchange
