module

public import Oka.HyperEdgeComposite
public import Oka.HyperDerivedEdge
public import Oka.HyperComparisonUnit

/-! Compatibility of the edge with composition, after precomposition with the derived unit of the composite. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 96000
universe v u v' u' w w' u₁ v₁ w₁
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable {S T : ShortComplex C}
variable {E : Type u₁} [Category.{v₁} E] [Abelian E]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w₁} E]
variable [EnoughInjectives C] [EnoughInjectives D]
open DerivedCategory
variable (n : ℤ)

theorem edges_before (K : CochainComplex.Plus C) :
    (Plus.homologyFunctor E n).map ((F ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫
      (edge (F ⋙ G) n).app (Plus.Q.obj K) =
    ((Plus.homologyFunctor E n).map
      (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)) ≫
        (edge G n).app (Plus.Q.obj (F.mapCochainComplexPlus.obj K))) ≫
      G.map ((Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K) ≫
        (edge F n).app (Plus.Q.obj K)) := by
  rw [unit_edge,unit_edge,unit_edge,hom_comp,assoc,assoc,assoc,← G.map_comp,
    Iso.inv_hom_id_app_assoc,G.map_comp]
  rfl

theorem edge_twice (K : CochainComplex.Plus C) :
    (Plus.homologyFunctor E n).map ((F ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫
      (edge (F ⋙ G) n).app (Plus.Q.obj K) =
    (Plus.homologyFunctor E n).map ((F ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫
      (Plus.homologyFunctor E n).map ((Hyper.comparison F G).app (Plus.Q.obj K)) ≫
        (edge G n).app (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K)) ≫
          G.map ((edge F n).app (Plus.Q.obj K)) := by
  rw [edges_before,← CategoryTheory.Functor.map_comp_assoc,comparison_unit,
    (Plus.homologyFunctor E n).map_comp,assoc,assoc]
  erw [edge_natural_assoc G n (F.rightDerivedFunctorPlusUnit.app K),G.map_comp]
  rfl
end Oka.Grauert.Hyper.Exchange
