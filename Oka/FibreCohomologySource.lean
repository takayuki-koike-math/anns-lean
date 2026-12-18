module

public import Oka.FibreCohomologyFunctor
public import Oka.FibreCohomologySpecialize

/-! The residue functor and the specialization natural transformation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}

theorem onResidue_id (P : SheafOfModules.{0} Y.R) (y : Y) :
    onResidue (𝟙 P) y = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (residueEquiv (pointIn y) star P).injective
  rw [onResidue_apply,CategoryTheory.Functor.map_id,ComplexStalk.id]
  rfl

theorem onResidue_comp (u : P ⟶ Q) (v : Q ⟶ A) (y : Y) :
    onResidue (u ≫ v) y = (onResidue v y).comp (onResidue u y) := by
  apply LinearMap.ext
  intro x
  apply (residueEquiv (pointIn y) star A).injective
  rw [onResidue_apply,LinearMap.comp_apply,onResidue_apply,onResidue_apply,
    Functor.map_comp,ComplexStalk.comp]

set_option backward.isDefEq.respectTransparency false in
theorem onResidue_add (u v : P ⟶ Q) (y : Y) :
    onResidue (u + v) y = onResidue u y + onResidue v y := by
  let _ := Projection.pull_additive (pointIn y)
  apply LinearMap.ext
  intro x
  apply (residueEquiv (pointIn y) star Q).injective
  rw [onResidue_apply,LinearMap.add_apply,map_add,onResidue_apply,onResidue_apply,
    Functor.map_add,Perfect.morph_plus]

def residueFunctor (y : Y) : SheafOfModules.{0} Y.R ⥤ ModuleCat.{0} ℂ where
  obj P := ModuleCat.of ℂ (LocalRank.space Y.T Y.scalars P y)
  map u := ModuleCat.ofHom (onResidue u y)
  map_id P := ModuleCat.hom_ext (onResidue_id P y)
  map_comp u v := ModuleCat.hom_ext (onResidue_comp u v y)

instance (y : Y) : (residueFunctor y).Additive where
  map_add {_ _ u v} := ModuleCat.hom_ext (onResidue_add u v y)

def specialization (f : X ⟶ Y) (q : ℕ) (y : Y) :
    image f q ⋙ residueFunctor y ⟶ functor f q y where
  app M := ModuleCat.ofHom (Y := ↥(group f M q y)) (specialize f M q y)
  naturality M N u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (naturality f u q y x).symm
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
