module

public import Oka.AnalyticSpaceBaseStructureUnit

/-! The actual comparison for direct images of structure sheaves preserves the map from the unit object. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

def structureArrow : (pull k).obj (ProperImage.directStructure f) ⟶ ProperImage.directStructure g :=
  Ringed.adjoint k.lift.σ (plain (commutes sq.w) (Evaluated.unitMap j.lift.σ))

theorem structure_triangle :
    Ringed.unit k.lift.σ (ProperImage.directStructure f) ≫
      (direct k.lift.σ).map (structureArrow sq) =
        plain (commutes sq.w) (Evaluated.unitMap j.lift.σ) :=
  Ringed.triangle _ _

theorem structure_eq :
    structureArrow sq = ordinary sq (SheafOfModules.unit X.R) ≫
      (direct g.lift.σ).map (Ringed.backUnit j.lift.σ).hom := by
  apply Ringed.unique k.lift.σ
  rw [structure_triangle,Functor.map_comp,← Category.assoc,ordinary_triangle]
  unfold plain
  rw [Category.assoc,← forward_natural,← Category.assoc,← Functor.map_comp,unit_triangle]

theorem structure_square :
    (pull k).map (Evaluated.unitMap f.lift.σ) ≫ structureArrow sq =
      (Ringed.backUnit k.lift.σ).hom ≫ Evaluated.unitMap g.lift.σ := by
  apply Ringed.unique k.lift.σ
  rw [Functor.map_comp,Functor.map_comp,Ringed.unit_natural_assoc,structure_triangle,
    ← Category.assoc (Ringed.unit k.lift.σ (SheafOfModules.unit Y.R)),unit_triangle]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => (commutes sq.w).scalars U.unop x
end BaseChange
end Oka.Grauert.AnalyticSpace
