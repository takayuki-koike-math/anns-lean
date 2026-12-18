module

public import Oka.HyperActionPasting

/-! Transport of the derived comparison along equal presentations of the two horizontal functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 75000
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
variable {J' : S ⥤ T} {P' : C ⥤ D} [J'.Additive] [P'.Additive]
variable [PreservesFiniteLimits P] [PreservesFiniteLimits P']
variable [IsIso (Hyper.comparison J' F)] [IsIso (Hyper.comparison G P')]
variable (r : J' ⋙ F ≅ G ⋙ P')
variable {K : CochainComplex.Plus T} {U : CochainComplex.Plus S}
variable (a : K ⟶ J.mapCochainComplexPlus.obj U) (b : K ⟶ J'.mapCochainComplexPlus.obj U)

theorem act_heq (ej : J = J') (ep : P = P') (ez : HEq z r) (eu : HEq a b) (n : ℤ) :
    HEq (act z a n) (act r b n) := by
  subst J' P'
  obtain rfl := eq_of_heq ez
  obtain rfl := eq_of_heq eu
  rfl
end Oka.Grauert.Hyper.Exchange
