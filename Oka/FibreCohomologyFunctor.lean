module

public import Oka.FibreCohomologyLaws
public import Oka.FibreCohomologyExactLinear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! An additive functor of fibre cohomology. Homology of a three-term complex in ModuleCat by ranks. -/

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

def functor (f : X ⟶ Y) (q : ℕ) (y : Y) : SheafOfModules.{0} X.R ⥤ ModuleCat.{0} ℂ where
  obj M := group f M q y
  map {M N} u := ModuleCat.ofHom (X := ↥(group f M q y)) (Y := ↥(group f N q y))
    (atFibre f u q y)
  map_id M := ModuleCat.hom_ext (atFibre_id f M q y)
  map_comp u v := ModuleCat.hom_ext (atFibre_comp f u v q y)

instance (f : X ⟶ Y) (q : ℕ) (y : Y) : (functor f q y).Additive where
  map_add {_ _ u v} := ModuleCat.hom_ext (atFibre_add f u v q y)

theorem moduleCat_balance (S : ShortComplex (ModuleCat.{0} ℂ)) [FiniteDimensional ℂ ↥S.X₂] :
    Module.finrank ℂ ↥S.homology + Module.finrank ℂ (LinearMap.range S.f.hom) =
      Module.finrank ℂ (LinearMap.ker S.g.hom) := by
  rw [S.moduleCatHomologyIso.toLinearEquiv.finrank_eq]
  change Module.finrank ℂ (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) +
    _ = _
  unfold ShortComplex.moduleCatToCycles
  rw [LinearMap.range_codRestrict]
  exact middle_linear S.f.hom S.g.hom (congrArg ModuleCat.Hom.hom S.zero)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
