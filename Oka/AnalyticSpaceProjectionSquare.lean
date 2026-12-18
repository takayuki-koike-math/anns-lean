module

public import Oka.AnalyticSpaceProjectionStalk

/-! Degree-zero compatibility between multiplication and the base-change morphism before adjunction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (c : j ≫ f = g ≫ k)
variable {M : SheafOfModules.{0} X.R} {P : SheafOfModules.{0} W.R}
variable (v : M ⟶ push j.lift.σ P)

open ProperImage

def algebra : directStructure k ⟶ push f.lift.σ (directStructure j) :=
  BaseSquare.plain (commutes c.symm) (Evaluated.unitMap g.lift.σ)

theorem square_plain :
    plain f (algebra c) (multiply j v) ≫ BaseSquare.forward (commutes c) P =
      multiply k (BaseSquare.plain (commutes c) v) := by
  apply Tensor.ext
  intro U s t
  apply (upstairs k.lift.σ _ U).injective
  rw [← action_comp,multiply_pair]
  let i := BaseSquare.inc (commutes c) U
  let l := BaseSquare.inc (commutes c.symm) U
  let b := upstairs f.lift.σ M U t
  let a := Transfer.pull g.lift.σ (pre k.base U) (ringUp k.lift.σ U s)
  change rst P i (upstairs j.lift.σ P _
    (upstairs f.lift.σ _ U (action (plain f (algebra c) (multiply j v)) U (Tensor.pair s t)))) =
      a • rst P i (upstairs j.lift.σ P _ (action v _ b))
  rw [plain_pair,multiply_pair,rst_smul]
  change ρ W.R i (ρ W.R l a) • _ = _
  rw [Transfer.rr,ρ_id]

theorem square_zero :
    derived f (algebra c) (multiply j v) 0 ≫ exchange c (𝟙 (push j.lift.σ P)) 0 =
      multiply k (exchange c v 0) := by
  have h := multiply_natural k (BaseSquare.plain (commutes c) v)
    (𝟙 (push f.lift.σ M)) (Grauert.zeroth g.lift.σ P).inv
    (BaseSquare.plain (commutes c) v ≫ (direct k.lift.σ).map (Grauert.zeroth g.lift.σ P).inv)
    (Category.id_comp _)
  rw [Tensor.map_id,Category.id_comp] at h
  have d := multiply_natural k (exchange c v 0)
    (Grauert.zeroth f.lift.σ M).hom (𝟙 _)
    (BaseSquare.plain (commutes c) v ≫ (direct k.lift.σ).map (Grauert.zeroth g.lift.σ P).inv)
    (by rw [(direct k.lift.σ).map_id,Category.comp_id]; rfl)
  rw [(direct k.lift.σ).map_id,Category.comp_id,h,← square_plain c v] at d
  rw [← d]
  unfold exchange
  rw [derived_zero,zero,BaseSquare.derived_zero,BaseSquare.zero,Category.assoc,Category.assoc,
    Iso.inv_hom_id_assoc,BaseSquare.plain,(direct f.lift.σ).map_id,Category.id_comp,Category.assoc]
end Projection
end Oka.Grauert.AnalyticSpace
