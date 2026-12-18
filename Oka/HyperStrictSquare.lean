module

public import Oka.HyperDerivedSquare

/-! A strict map K ⟶ J U gives a map into RJ on the derived category, compatibly with maps in any degree. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (J : C ⥤ D) [J.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
variable {K L : CochainComplex.Plus D} {U V : CochainComplex.Plus C}
variable {u : K ⟶ J.mapCochainComplexPlus.obj U} {v : L ⟶ J.mapCochainComplexPlus.obj V}

def lift (u : K ⟶ J.mapCochainComplexPlus.obj U) :
    Plus.Q.obj K ⟶ J.rightDerivedFunctorPlus.obj (Plus.Q.obj U) :=
  arrow J J.rightDerivedFunctorPlusUnit u

theorem lift_eq (u : K ⟶ J.mapCochainComplexPlus.obj U) :
    lift J u = Plus.Q.map u ≫ J.rightDerivedFunctorPlusUnit.app U := rfl

@[reassoc]
theorem lift_natural (a : K ⟶ L) (b : U ⟶ V)
    (h : a ≫ v = u ≫ J.mapCochainComplexPlus.map b) :
    Plus.Q.map a ≫ lift J v = lift J u ≫ J.rightDerivedFunctorPlus.map (Plus.Q.map b) :=
  arrow_natural J J.rightDerivedFunctorPlusUnit a b h

@[reassoc]
theorem lift_shift {r : ℤ} (a : K ⟶ L⟦r⟧) (b : U ⟶ V⟦r⟧)
    (h : a ≫ v⟦r⟧' = u ≫ ShiftedHom.map b J.mapCochainComplexPlus) :
    ShiftedHom.map a Plus.Q ≫ (lift J v)⟦r⟧' =
      lift J u ≫ ShiftedHom.map (ShiftedHom.map b Plus.Q) J.rightDerivedFunctorPlus :=
  arrow_shift J J.rightDerivedFunctorPlusUnit a b h
end Oka.Grauert.Hyper.Exchange
