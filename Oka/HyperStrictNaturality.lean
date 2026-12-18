module

public import Oka.HyperStrictExchange

/-! The cohomology comparison is natural on strict diagrams and respects shifted maps of such diagrams. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 148000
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
variable [PreservesFiniteLimits P]
variable (v : L ⟶ J.mapCochainComplexPlus.obj V)

@[reassoc]
theorem act_natural (n : ℤ) (a : K ⟶ L) (b : U ⟶ V)
    (h : a ≫ v = u ≫ J.mapCochainComplexPlus.map b) :
    (derivedH F n).map (Plus.Q.map a) ≫ act z v n =
      act z u n ≫ P.map ((derivedH G n).map (Plus.Q.map b)) :=
  send_natural P (exchangeIso z).hom n _ _ (lift_natural J a b h)

@[reassoc]
theorem act_link {r : ℤ} (n m : ℤ) (e : r+n=m)
    (a : K ⟶ L⟦r⟧) (b : U ⟶ V⟦r⟧) (h : a ≫ v⟦r⟧' = u ≫ ShiftedHom.map b J.mapCochainComplexPlus) :
    derivedLink F (ShiftedHom.map a Plus.Q) n m e ≫ act z v m =
      act z u n ≫ P.map (derivedLink G (ShiftedHom.map b Plus.Q) n m e) :=
  send_link P (exchangeIso z).hom n m e _ _ (lift_shift J a b h)

@[reassoc]
theorem act_unit (n : ℤ) :
    (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K) ≫ act z u n =
      (Plus.homologyFunctor D n).map (Plus.Q.map (original z u)) ≫
        (factorH D n).hom.app (P.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj U)) ≫
          hom P ((G.mapCochainComplexPlus.obj U).obj.sc n) ≫
            P.map ((factorH C n).inv.app (G.mapCochainComplexPlus.obj U)) ≫
              P.map ((Plus.homologyFunctor C n).map (G.rightDerivedFunctorPlusUnit.app U)) := by
  rw [act_eq,← CategoryTheory.Functor.map_comp_assoc,lifted_unit,
    CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,assoc,assoc]
  erw [edge_natural P n (G.rightDerivedFunctorPlusUnit.app U),unit_edge_assoc]
end Oka.Grauert.Hyper.Exchange
