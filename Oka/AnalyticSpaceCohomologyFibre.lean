module

public import Oka.AnalyticSpaceCohomologyPoint
public import Oka.AnalyticSpaceBaseCanonical
public import Oka.ClosedFibreVariation

/-! Comparison of the cohomology of a categorical analytic fibre with closed-fibre cohomology. The analytic fibre carries the full pullback sheaf, including nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily


namespace Cohomology
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)

def closed (h : ProperSupport f.base M) :
    ↥(ClosedFibre.H f.lift M Y.scalars X.scalars q y) ≃ₗ[ℂ]
      G Y.scalars ((image f q).obj (closedCoefficients f.lift X.scalars {y} M)) y :=
  (TraceGerm.complexLinear f.lift.σ Y.scalars y _ q
    (TraceChange.proper_epi h (toClosed f.lift X.scalars {y} M))).symm

def actual {j : W ⟶ X} {g : W ⟶ pt} {k : pt ⟶ Y}
    (sq : IsPullback j g f k) (p : pt) (h : ProperSupport f.base M) :
    ↥(ClosedFibre.H f.lift M Y.scalars X.scalars q (k.base p)) ≃ₗ[ℂ]
      ↥(H W ((BaseChange.pull j).obj M) q) :=
  (closed f M q (k.base p) h).trans ((BaseChange.pointEquiv sq M q p h).trans
    (point g _ q p))

abbrev fibreSpace (f : X ⟶ Y) (y : Y) := pullback f (pointIn y)

abbrev restriction (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (y : Y) :=
  (BaseChange.pull (pullback.fst f (pointIn y))).obj M

abbrev group := H (fibreSpace f y) (restriction f M y) q

def dimension : ℕ := Module.finrank ℂ ↥(group f M q y)

def identify (h : ProperSupport f.base M) :
    ↥(ClosedFibre.H f.lift M Y.scalars X.scalars q y) ≃ₗ[ℂ] ↥(group f M q y) :=
  actual f M q (FibreProduct.canonical f (pointIn y)) star h

theorem dimensions (h : ProperSupport f.base M) :
    dimension f M = ClosedFibre.h f.lift M Y.scalars X.scalars :=
  funext fun i => funext fun p => (identify f M i p h).symm.finrank_eq

theorem fibre_finite (h : ProperSupport f.base M) (m : Coherent X.R M) :
    FiniteDimensional ℂ ↥(group f M q y) :=
  finite (pullback.snd f (pointIn y)) _ q
    (BaseChange.proper_module (FibreProduct.canonical f (pointIn y)) h)
    (BaseChange.coherent_pull _ m)
end Cohomology
end Oka.Grauert.AnalyticSpace
