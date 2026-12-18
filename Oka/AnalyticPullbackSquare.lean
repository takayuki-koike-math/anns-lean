module

public import Oka.AnalyticPullbackClosedEquiv
public import Oka.AnalyticPullbackStructure
public import Oka.BaseSquareDefinition

/-! The square of the analytic fibre product in the formalism of base change for ringed spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)

theorem square : BaseSquare.Commutes (liftReduced u).σ (vertical u v a c b).σ
    (topMap u v a c b).σ (liftReduced v).σ where
  square := square_points u v a c
  scalars := square_sections u v a c b

omit [T2Space Y] in
theorem fibre_lift (z : Z) (p : Fiber (second u v a c) z) :
    f (first u v a c p.val) = r z :=
  (square_points u v a c p.val).trans (congrArg r p.property)
end Oka.Grauert.AnalyticPullback
