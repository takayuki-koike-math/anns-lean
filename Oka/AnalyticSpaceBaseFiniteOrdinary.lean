module

public import Oka.AnalyticSpaceBaseFiniteJets
public import Oka.AnalyticSpaceBaseCanonical
public import Oka.AnalyticSpaceGrauert
public import Oka.SquareFlatClosed

/-! Ordinary base change for an arbitrary analytic square with finite proper vertical map and coherent coefficients. -/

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
variable (M : SheafOfModules.{0} X.R)
variable (h : IsProperMap f.base) (e : FiniteOver f.base) (m : Coherent X.R M)
include h e m

theorem finite_tensor (p : Z) :
    Function.Bijective (IdealOver.tensor k.lift.σ Y.scalars Z.scalars p
      (plain (commutes sq.w) (Ringed.unit j.lift.σ M)) Z.T Y.T) := by
  let _ := ring Y.T (k.base p)
  let _ := ring Z.T p
  let _ := isLocal Z.T Z.atlas p
  let _ := noetherian Z.T Z.atlas p
  let _ := structureAt Y.scalars (push f.lift.σ M) (k.base p)
  let _ := structureAt Z.scalars (push g.lift.σ ((pull j).obj M)) p
  have a := coherent_via_iso (zeroth f.lift.σ M).symm (grauert f h m 0)
  have b := coherent_via_iso (zeroth g.lift.σ ((pull j).obj M)).symm
    (grauert g (proper sq h) (coherent_pull j m) 0)
  let _ := StalkModule.finite Y.scalars _ (k.base p) a.1
  let _ := StalkModule.finite Z.scalars _ p b.1
  exact BaseTensor.bijective_of_jets
    (Ringed.stalkMap k.lift.σ Y.scalars Z.scalars p (plain (commutes sq.w) (Ringed.unit j.lift.σ M)))
    (maximal Y.T (k.base p)) (maximal Z.T p) (StalkModule.maximal_ne_top p Z.T Z.atlas)
    ((StalkRing.jacobson Z.T Z.atlas p).trans Ideal.jacobson_bot).le
    (quotient_test k.lift p Y.atlas) (finite_jets sq M h e p)

theorem finite_ordinary : IsIso (ordinary sq M) :=
  (Ringed.adjoint_iso k.lift.σ Y.scalars Z.scalars _ Z.T Y.T).mpr
    (finite_tensor sq M h e m)

theorem finite_zero : IsIso (change sq 0 M) :=
  (ordinary_iso sq M).mp (finite_ordinary sq M h e m)
end BaseChange
end Oka.Grauert.AnalyticSpace
