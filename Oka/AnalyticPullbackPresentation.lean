module

public import Oka.AnalyticPullbackPair
public import Oka.AnalyticPullbackExtension
public import Oka.AnalyticChartClosed

/-! The fibre product is a locally presented complex space with canonical complex scalars on both projections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)

theorem inclusion_preserves :
    AnalyticChart.Preserves (inclusion u v a c b) (constants u v a c)
      (Cartesian.atlas a c).scalars :=
  AnalyticChart.inclusion (unthick (product a c)) (ideal u v a c) (Cartesian.atlas a c)
    (AnalyticEqualizer.local_equations _ _ (Cartesian.atlas a c) b) _

theorem presented :
    AnalyticChart.Presented (thick u v a c b) (constants u v a c) :=
  (AnalyticChart.presented (Cartesian.atlas a c)).pull (inclusion_preserves u v a c b)
    (quotient_surjective u v a c b)

theorem top_preserves :
    AnalyticChart.Preserves (topMap u v a c b) (constants u v a c) a.scalars :=
  (inclusion_preserves u v a c b).comp
    (AnalyticChart.reduced (Cartesian.atlas a c) a (fstMap a c))

theorem vertical_preserves :
    AnalyticChart.Preserves (vertical u v a c b) (constants u v a c) c.scalars :=
  (inclusion_preserves u v a c b).comp
    (AnalyticChart.reduced (Cartesian.atlas a c) c (sndMap a c))
end Oka.Grauert.AnalyticPullback
