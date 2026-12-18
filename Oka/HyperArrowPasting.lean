module

public import Oka.HyperExchangePasting
public import Oka.HyperDerivedSquare
public import Oka.HyperEdgeTransitivity

/-! Pasting of derived exchange arrows and of the resulting maps on cohomology. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 118000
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
variable {X : Plus T} {Y : Plus S} {Z : Plus A}
variable (a : X ⟶ J.rightDerivedFunctorPlus.obj Y)
variable (b : Y ⟶ L.rightDerivedFunctorPlus.obj Z)
variable (c : X ⟶ (L ⋙ J).rightDerivedFunctorPlus.obj Z)

variable (e : Pastes z w r)
variable (h : c ≫ (Hyper.comparison L J).app Z =
  a ≫ J.rightDerivedFunctorPlus.map b)
include e h

theorem arrow_paste :
    arrow (R ⋙ P) (exchangeIso r).hom c ≫
      (Hyper.comparison R P).app (H.rightDerivedFunctorPlus.obj Z) =
    arrow P (exchangeIso z).hom a ≫
      P.rightDerivedFunctorPlus.map (arrow R (exchangeIso w).hom b) := by
  unfold arrow
  rw [assoc,exchange_pasting_app z w r e,← F.rightDerivedFunctorPlus.map_comp_assoc,h,
    F.rightDerivedFunctorPlus.map_comp,assoc,exchange_naturality_assoc,
    P.rightDerivedFunctorPlus.map_comp,assoc]

variable [PreservesFiniteLimits R] [PreservesFiniteLimits P]

theorem send_paste (n : ℤ) :
    send (R ⋙ P) (exchangeIso r).hom c n =
      send P (exchangeIso z).hom a n ≫ P.map (send R (exchangeIso w).hom b n) :=
  over_comp R P n _ _ _ (arrow_paste z w r a b c e h)
end Oka.Grauert.Hyper.Exchange
