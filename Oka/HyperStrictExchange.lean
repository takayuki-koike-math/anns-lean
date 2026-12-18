module

public import Oka.HyperExchangeIso

/-! Comparison on strict diagrams and the computation with the canonical units before taking cohomology. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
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
variable {K L : CochainComplex.Plus T} {U V : CochainComplex.Plus S}
variable (u : K ⟶ J.mapCochainComplexPlus.obj U)

def lifted :
    F.rightDerivedFunctorPlus.obj (Plus.Q.obj K) ⟶
      P.rightDerivedFunctorPlus.obj (G.rightDerivedFunctorPlus.obj (Plus.Q.obj U)) :=
  arrow P (exchangeIso z).hom (lift J u)

def original :
    F.mapCochainComplexPlus.obj K ⟶
      P.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj U) :=
  F.mapCochainComplexPlus.map u ≫ z.hom.mapCochainComplexPlus.app U

@[reassoc]
theorem lifted_unit :
    F.rightDerivedFunctorPlusUnit.app K ≫ lifted z u =
      Plus.Q.map (original z u) ≫
        P.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj U) ≫
          P.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnit.app U) := by
  unfold lifted arrow original
  rw [lift_eq,F.rightDerivedFunctorPlus.map_comp,assoc]
  have a : F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (Plus.Q.map u) =
      Plus.Q.map (F.mapCochainComplexPlus.map u) ≫
        F.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj U) :=
    (F.rightDerivedFunctorPlusUnit.naturality u).symm
  rw [← assoc,a,assoc,exchange_unit,CategoryTheory.Functor.map_comp,assoc]

variable [PreservesFiniteLimits P]

def act (n : ℤ) :
    (derivedH F n).obj (Plus.Q.obj K) ⟶ P.obj ((derivedH G n).obj (Plus.Q.obj U)) :=
  send P (exchangeIso z).hom (lift J u) n

theorem act_eq (n : ℤ) :
    act z u n = (Plus.homologyFunctor D n).map (lifted z u) ≫
      (edge P n).app (G.rightDerivedFunctorPlus.obj (Plus.Q.obj U)) := rfl
end Oka.Grauert.Hyper.Exchange
