module

public import Oka.HyperFocalMap
public import Oka.HyperBottomEdge

/-! The map from a term to the derived image of a complex with isolated term. It is an isomorphism when the derived edge is invertible. -/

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
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
open DerivedCategory
variable {K L : CochainComplex.Plus C} {n : ℤ}
variable (k : Isolated (K.obj.sc n)) (l : Isolated (L.obj.sc n))
variable [EnoughInjectives C]

def termUnit : F.obj (K.obj.X n) ⟶ (derivedH F n).obj (Plus.Q.obj K) :=
  (term (isolated_map F k)).inv ≫ (Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K)

@[reassoc]
theorem termUnit_natural (u : K ⟶ L) :
    F.map (u.hom.f n) ≫ termUnit F l =
      termUnit F k ≫ (derivedH F n).map (Plus.Q.map u) := by
  have h : F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (Plus.Q.map u) =
      Plus.Q.map (F.mapCochainComplexPlus.map u) ≫ F.rightDerivedFunctorPlusUnit.app L :=
    (F.rightDerivedFunctorPlusUnit.naturality u).symm
  unfold termUnit
  erw [assoc (term (isolated_map F k)).inv,← cancel_epi (term (isolated_map F k)).hom,
    Iso.hom_inv_id_assoc,← (Plus.homologyFunctor D n).map_comp,h,
    (Plus.homologyFunctor D n).map_comp,
    ← term_natural_assoc (isolated_map F k) (isolated_map F l) (F.mapCochainComplexPlus.map u),
    Iso.hom_inv_id_assoc]

variable [PreservesFiniteLimits F]

@[reassoc]
theorem termUnit_edge :
    termUnit F k ≫ (edge F n).app (Plus.Q.obj K) = F.map (term k).inv := by
  unfold termUnit
  erw [assoc,unit_edge,term_formula F k,Iso.inv_hom_id_assoc]

theorem termUnit_iso (h : IsIso ((edge F n).app (Plus.Q.obj K))) : IsIso (termUnit F k) :=
  IsIso.of_isIso_fac_right (termUnit_edge F k)
end Oka.Grauert.Hyper.Exchange
