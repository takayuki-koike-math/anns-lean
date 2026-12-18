module

public import Oka.FibreCohomologyEdge
public import Oka.TopDegreeRestriction
public import Oka.CohomologyLinearMaps

/-! A point comparison natural in the coefficient sheaf, fixed by the Leray edge. -/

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
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

def canonicalPoint (t : X ⟶ pt) (M : SheafOfModules.{0} X.R) (q : ℕ) (p : pt) :
    ↥(H X M q) ≃ₗ[ℂ] G pt.scalars ((image t q).obj M) p :=
  (LinearEquiv.ofBijective (TopDegree.edge t M q) (Leray.point_bijective t.lift.σ M q)).trans
    (sectionsEquiv pt.scalars (fun x _ => Subsingleton.elim x p))

variable (t : X ⟶ pt)

theorem point_natural (q : ℕ) (p : pt) (u : M ⟶ N) (v : ↥(H X M q)) :
    morph pt.scalars p ((image t q).map u) (canonicalPoint t M q p v) =
      canonicalPoint t N q p (Serre.linearMap X.scalars q u v) := by
  have hp : p ∈ (⊤ : Opens pt) := trivial
  refine (ComplexStalk.morph_germ pt.scalars ((image t q).map u) hp
    (Leray.edge t.lift.σ M q v)).trans ?_
  exact congrArg (ComplexStalk.germ pt.scalars _ hp) (Leray.natural t.lift.σ q u v)

theorem point_natural_symm (q : ℕ) (p : pt) (u : M ⟶ N) (v : G pt.scalars ((image t q).obj M) p) :
    (canonicalPoint t N q p).symm (morph pt.scalars p ((image t q).map u) v) =
      Serre.linearMap X.scalars q u ((canonicalPoint t M q p).symm v) := by
  apply (canonicalPoint t N q p).injective
  rw [LinearEquiv.apply_symm_apply,← point_natural,LinearEquiv.apply_symm_apply]
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
