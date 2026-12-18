module

public import Oka.AnalyticSpaceCohomologyFibreBeta
public import Oka.AnalyticSpaceCohomologyPointTest
public import Oka.AnalyticSpaceBasePoint

/-! The residue-space map to the cohomology of the analytic fibre, defined using the categorical comparison at that point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily


namespace Cohomology
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)

abbrev residue := LocalRank.space Y.T Y.scalars ((image f q).obj M) y

def beta : residue f M q y →ₗ[ℂ] ↥(group f M q y) :=
  fibreBeta (FibreProduct.canonical f (pointIn y)) M q star

theorem beta_injective :
    Function.Injective (beta f M q y) ↔ Mono (pointMap f M q y) :=
  fibreBeta_injective (FibreProduct.canonical f (pointIn y)) M q star

theorem beta_onto :
    Function.Surjective (beta f M q y) ↔ Epi (pointMap f M q y) :=
  fibreBeta_onto (FibreProduct.canonical f (pointIn y)) M q star

theorem beta_bijective :
    Function.Bijective (beta f M q y) ↔ IsIso (pointMap f M q y) :=
  fibreBeta_bijective (FibreProduct.canonical f (pointIn y)) M q star

theorem good (h : ProperSupport f.base M) :
    Function.Surjective (beta f M q y) ↔ TraceChange.Good f.lift q y X.scalars M :=
  (beta_onto f M q y).trans (epic_iff f M q y h)

theorem bijective_iff (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : FlatAlong f.lift M y X.scalars) :
    Function.Bijective (beta f M q y) ↔ Function.Surjective (beta f M q y) :=
  (beta_bijective f M q y).trans ((BaseChange.point_iso
    (FibreProduct.canonical f (pointIn y)) h q m l).trans (good f M q y h).symm)
end Cohomology
end Oka.Grauert.AnalyticSpace
