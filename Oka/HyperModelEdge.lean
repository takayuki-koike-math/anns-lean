module

public import Oka.HyperRawEdge

/-! The derived edge respects shifted arrows from injective cochain models. The proof uses only the unit and ordinary cohomology. -/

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
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C] [PreservesFiniteLimits F]
open DerivedCategory
variable {K L : CochainComplex.Plus C} {r : ℤ} (n m : ℤ) (e : r+n=m)

omit [PreservesFiniteLimits F] in
@[reassoc]
theorem unit_link (u : K ⟶ L⟦r⟧) :
    (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K) ≫
      link (ShiftedHom.map (ShiftedHom.map u Plus.Q) F.rightDerivedFunctorPlus) n m e =
    link (ShiftedHom.map (ShiftedHom.map u F.mapCochainComplexPlus) Plus.Q) n m e ≫
      (Plus.homologyFunctor D m).map (F.rightDerivedFunctorPlusUnit.app L) := by
  rw [← link_pre,square₂ u _ _ _ _ F.rightDerivedFunctorPlusUnit,link_post]

@[reassoc]
theorem model_edge [IsIso (F.rightDerivedFunctorPlusUnit.app K)] (u : K ⟶ L⟦r⟧) :
    link (ShiftedHom.map (ShiftedHom.map u Plus.Q) F.rightDerivedFunctorPlus) n m e ≫
      (edge F m).app (Plus.Q.obj L) =
    (edge F n).app (Plus.Q.obj K) ≫ F.map (link (ShiftedHom.map u Plus.Q) n m e) := by
  rw [← cancel_epi ((Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K)),
    unit_link_assoc,unit_edge,unit_edge_assoc,link_Q,link_Q,assoc,assoc,
    Iso.inv_hom_id_app_assoc,raw_edge_assoc,F.map_comp,F.map_comp,
    ← F.map_comp_assoc,Iso.inv_hom_id_app]
  erw [F.map_id,id_comp]
end Oka.Grauert.Hyper.Exchange
