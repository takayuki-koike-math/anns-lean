module

public import Oka.AnalyticSpaceCohomologyFibre
public import Oka.AnalyticSpaceCohomologyConjugate
public import Oka.AnalyticSpaceBasePoint

/-! Specialization from the residue of the direct image to the actual fibre for an arbitrary analytic fibre square. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 75000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily


namespace Cohomology
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ Y} {k : pt ⟶ Y}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R)
variable (q : ℕ) (p : pt)

def fibreBeta : LocalRank.space Y.T Y.scalars ((image f q).obj M) (k.base p) →ₗ[ℂ]
    ↥(H W ((BaseChange.pull j).obj M) q) :=
  transport p (BaseChange.change sq q M) (BaseChange.residueEquiv k p _)
    (point g _ q p)

theorem fibreBeta_apply (h : ProperSupport f.base M)
    (x : G Y.scalars ((image f q).obj M) (k.base p)) :
    fibreBeta sq M q p (LocalRank.project Y.T Y.scalars ((image f q).obj M) (k.base p) x) =
      point g ((BaseChange.pull j).obj M) q p (BaseChange.pointEquiv sq M q p h
        (BaseChange.specializeAt (f := f) M q (k.base p) x)) :=
  transport_formula p (BaseChange.change sq q M) (BaseChange.residueEquiv k p _)
    (point g ((BaseChange.pull j).obj M) q p)
    _ _ _ (BaseChange.residue_apply k p _ x) (BaseChange.point_formula sq M q p h x)

theorem fibreBeta_injective :
    Function.Injective (fibreBeta sq M q p) ↔ Mono (BaseChange.change sq q M) :=
  transport_injective p (BaseChange.change sq q M)
    (BaseChange.residueEquiv k p _) (point g _ q p)

theorem fibreBeta_onto :
    Function.Surjective (fibreBeta sq M q p) ↔ Epi (BaseChange.change sq q M) :=
  transport_onto p (BaseChange.change sq q M)
    (BaseChange.residueEquiv k p _) (point g _ q p)

theorem fibreBeta_bijective :
    Function.Bijective (fibreBeta sq M q p) ↔ IsIso (BaseChange.change sq q M) :=
  transport_bijective p (BaseChange.change sq q M)
    (BaseChange.residueEquiv k p _) (point g _ q p)
end Cohomology
end Oka.Grauert.AnalyticSpace
