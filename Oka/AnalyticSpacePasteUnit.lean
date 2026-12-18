module

public import Oka.AnalyticSpaceBaseModules

/-! Pseudofunctoriality of sheaf pullback, with the canonical isomorphism determined by the two adjunction units. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace} (f : X ⟶ Y) (j : W ⟶ X)
variable {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R} {L : SheafOfModules.{0} W.R}
variable (v : M ⟶ push f.lift.σ N) (w : N ⟶ push j.lift.σ L)

abbrev overComp : M ⟶ push (j ≫ f).lift.σ L :=
  v ≫ (direct f.lift.σ).map w

def pullCompose (M : SheafOfModules.{0} Y.R) :
    (pull (j ≫ f)).obj M ≅ (pull j).obj ((pull f).obj M) :=
  ((Ringed.adjunction (j ≫ f).lift.σ).leftAdjointUniq
    ((Ringed.adjunction f.lift.σ).comp (Ringed.adjunction j.lift.σ))).app M

@[reassoc] theorem pullCompose_unit (M : SheafOfModules.{0} Y.R) :
    Ringed.unit (j ≫ f).lift.σ M ≫ (direct (j ≫ f).lift.σ).map (pullCompose f j M).hom =
      overComp f j (Ringed.unit f.lift.σ M) (Ringed.unit j.lift.σ ((pull f).obj M)) :=
  (CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app
    (Ringed.adjunction (j ≫ f).lift.σ)
    ((Ringed.adjunction f.lift.σ).comp (Ringed.adjunction j.lift.σ)) M).trans
    (CategoryTheory.Adjunction.comp_unit_app
      (Ringed.adjunction f.lift.σ) (Ringed.adjunction j.lift.σ) M)

theorem adjoint_comp :
    Ringed.adjoint (j ≫ f).lift.σ (overComp f j v w) =
      (pullCompose f j M).hom ≫ (pull j).map (Ringed.adjoint f.lift.σ v) ≫
        Ringed.adjoint j.lift.σ w := by
  apply Ringed.unique (j ≫ f).lift.σ
  rw [Ringed.triangle,CategoryTheory.Functor.map_comp,pullCompose_unit_assoc]
  change v ≫ (direct f.lift.σ).map w =
    (Ringed.unit f.lift.σ M ≫ (direct f.lift.σ).map (Ringed.unit j.lift.σ ((pull f).obj M))) ≫
      (direct f.lift.σ).map ((direct j.lift.σ).map
        ((pull j).map (Ringed.adjoint f.lift.σ v) ≫ Ringed.adjoint j.lift.σ w))
  rw [Category.assoc,← Functor.map_comp,Functor.map_comp (direct j.lift.σ),
    Ringed.unit_natural_assoc,Ringed.triangle,Functor.map_comp,← Category.assoc,Ringed.triangle]
end BaseChange
end Oka.Grauert.AnalyticSpace
