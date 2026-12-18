module

public import Oka.FibreCohomologyPoint
public import Oka.ResidueRankPoint

/-! The maps on cohomology of actual analytic fibres, computed also by direct image to a point. -/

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
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

def atFibre (f : X ⟶ Y) (u : M ⟶ N) (q : ℕ) (y : Y) :
    ↥(group f M q y) →ₗ[ℂ] ↥(group f N q y) :=
  Serre.linearMap (fibreSpace f y).scalars q ((pull (pullback.fst f (pointIn y))).map u)

abbrev toPoint (f : X ⟶ Y) (u : M ⟶ N) (q : ℕ) (y : Y) :=
  (image (pullback.snd f (pointIn y)) q).map ((pull (pullback.fst f (pointIn y))).map u)

def toGerm (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) :
    ↥(group f M q y) ≃ₗ[ℂ] G pt.scalars
      ((image (pullback.snd f (pointIn y)) q).obj (Cohomology.restriction f M y)) star :=
  canonicalPoint (pullback.snd f (pointIn y)) _ q star

theorem on_germs (f : X ⟶ Y) (u : M ⟶ N) (q : ℕ) (y : Y) (v : ↥(group f M q y)) :
    toGerm f N q y (atFibre f u q y v) =
      morph pt.scalars star (toPoint f u q y) (toGerm f M q y v) :=
  (point_natural (pullback.snd f (pointIn y)) q star
    ((pull (pullback.fst f (pointIn y))).map u) v).symm

theorem transport_eq (f : X ⟶ Y) (u : M ⟶ N) (q : ℕ) (y : Y) :
    atFibre f u q y = transport star (toPoint f u q y) (toGerm f M q y) (toGerm f N q y).symm := by
  apply LinearMap.ext
  intro v
  exact (LinearEquiv.eq_symm_apply _).mpr (on_germs f u q y v)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
