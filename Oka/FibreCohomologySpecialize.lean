module

public import Oka.FibreCohomologyMaps
public import Oka.AnalyticSpaceBaseDetectEpi
public import Oka.StalkPowerBound

/-! Specialization normalized by the Leray edge and the induced map on the residue of a sheaf. -/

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

def onResidue (v : P ⟶ Q) (y : Y) :
    LocalRank.space Y.T Y.scalars P y →ₗ[ℂ] LocalRank.space Y.T Y.scalars Q y :=
  transport star ((pull (pointIn y)).map v) (residueEquiv (pointIn y) star P)
    (residueEquiv (pointIn y) star Q).symm

theorem onResidue_apply (v : P ⟶ Q) (y : Y) (x : LocalRank.space Y.T Y.scalars P y) :
    residueEquiv (pointIn y) star Q (onResidue v y x) =
      morph pt.scalars star ((pull (pointIn y)).map v)
        (residueEquiv (pointIn y) star P x) :=
  (residueEquiv (pointIn y) star Q).apply_symm_apply _

theorem onResidue_germ (v : P ⟶ Q) (y : Y) (x : G Y.scalars P y) :
    onResidue v y (LocalRank.project Y.T Y.scalars P y x) =
      LocalRank.project Y.T Y.scalars Q y (morph Y.scalars y v x) := by
  apply (residueEquiv (pointIn y) star Q).injective
  rw [onResidue_apply]
  exact (unitLinear_natural v (pointIn y) star x).symm

def specialize (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) :
    residue f M q y →ₗ[ℂ] ↥(group f M q y) :=
  transport star (pointMap f M q y) (residueEquiv (pointIn y) star _) (toGerm f M q y).symm

theorem specialize_germ (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)
    (v : residue f M q y) :
    toGerm f M q y (specialize f M q y v) = morph pt.scalars star (pointMap f M q y)
      (residueEquiv (pointIn y) star _ v) :=
  (toGerm f M q y).apply_symm_apply _

theorem naturality (f : X ⟶ Y) (u : M ⟶ N) (q : ℕ) (y : Y) (v : residue f M q y) :
    atFibre f u q y (specialize f M q y v) =
      specialize f N q y (onResidue ((image f q).map u) y v) := by
  apply (toGerm f N q y).injective
  rw [on_germs,specialize_germ,specialize_germ]
  rw [onResidue_apply,← ComplexStalk.comp,← ComplexStalk.comp]
  exact congrArg (fun a => morph pt.scalars star a (residueEquiv (pointIn y) star _ v))
    (BaseChange.natural (FibreProduct.canonical f (pointIn y)) q u).symm
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
