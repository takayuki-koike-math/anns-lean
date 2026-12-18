module

public import Oka.HyperArrowPasting
public import Oka.HyperLiftPasting
public import Oka.HyperStrictExchange

/-! Pasting formula for the exchange on bounded-below cochain complexes, in every degree and without any coherence hypothesis. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 127000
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
variable [PreservesFiniteLimits R] [PreservesFiniteLimits P]
variable {K : CochainComplex.Plus T} {U : CochainComplex.Plus S} {V : CochainComplex.Plus A}
variable (a : K ⟶ J.mapCochainComplexPlus.obj U)
variable (b : U ⟶ L.mapCochainComplexPlus.obj V)
variable (c : K ⟶ (L ⋙ J).mapCochainComplexPlus.obj V)

theorem act_paste (e : Pastes z w r) (h : c = a ≫ J.mapCochainComplexPlus.map b)
    (n : ℤ) :
    act r c n = act z a n ≫ P.map (act w b n) :=
  send_paste z w r (lift J a) (lift L b) (lift (L ⋙ J) c) e (lift_paste L J a b c h) n
end Oka.Grauert.Hyper.Exchange
