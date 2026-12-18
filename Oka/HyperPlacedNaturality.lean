module

public import Oka.HyperPlacedBoundary
public import Oka.HyperPlacedAction
public import Oka.HyperComparisonLadder

/-! Compatibility of the comparison on single objects with dimension shifting even if the pushforward of the second sequence fails to be exact. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' v₁ u₁ v₂ u₂ w w' w₁ w₂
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
variable [PreservesFiniteLimits P]
variable {A : ShortComplex T} {B : ShortComplex S}
variable (a : A.ShortExact) (b : B.ShortExact) (d : A ⟶ B.map J)

@[reassoc]
theorem placedAct_boundary (q : ℕ) :
    placedδ F a q ≫ placedAct z d.τ₁ (↑(q+1 : ℕ)) =
      placedAct z d.τ₃ q ≫ P.map (placedδ G b q) :=
  (place_diagram J 0 d).act_boundary z (place_exact 0 a) (place_exact 0 b) q (↑(q+1 : ℕ))
    (by omega)
end Oka.Grauert.Hyper.Exchange
