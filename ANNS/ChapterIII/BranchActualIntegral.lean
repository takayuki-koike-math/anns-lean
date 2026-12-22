module

public import ANNS.ChapterIII.CurveIntegralClass
public import ANNS.ChapterIII.IntersectionPullback

/-! # ANNS III.2.142, (198)–(199). The actual curvature integral on a branch, without a triangulation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

namespace Branch

open HolBundle Picard.Curve
variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X}

variable (B : Branch A.object) (L : HolBundle.Object A 1)

open Presentation MeasureTheory CurveMass

/-- The differential form obtained by pulling the given metric's curvature
back along the branch. -/
def pulledCurvature (g : L.data.Metric) : (B.pulled L).data.RealForms ⊤ 2 :=
  L.data.pullReal (F:=B.baseMap) (B.pulled L).data B.holomorphic ⊤ 2 (g.chernReal ⊤)

variable [MeasurableSpace B.Y] [BorelSpace B.Y] (G : Fundamental.Metric B.pure)

theorem metric_integral (g : (B.pulled L).data.Metric) :
    Hodge.integral G ((B.pulled L).data.asBase (g.chernReal ⊤)) =
      (B.degree (Line.cl L) : ℂ) := by
  rw [integral_chern G,degree_eq]
  exact congrArg Int.cast (topological_invariant B.space (algebraicDegree B.pure)
    ((Picard.c1_eq_iff B.space _ _).mp (B.pull_c1 L)))

theorem pulled_integral (g : L.data.Metric) :
    Hodge.integral G ((B.pulled L).data.asBase (B.pulledCurvature L g)) =
      (B.degree (Line.cl L) : ℂ) := by
  let _ : LocallyCompactSpace X := remark_2_30 (example_2_31_i A.manifold)
  let d := (B.pulled L).data.metric_exists.some
  exact (integral_same_class G (L.data.pullCycle (F:=B.baseMap)
    (B.pulled L).data B.holomorphic ⊤ 2 (g.chernCocycle ⊤)) (d.chernCocycle ⊤)
    (g.proposition_2_22_natural (F:=B.baseMap) B.holomorphic d)).trans
      (B.metric_integral L G d)

theorem period_integral (t : B.Triangles) (g : L.data.Metric) :
    Hodge.integral G ((B.pulled L).data.asBase (B.pulledCurvature L g)) =
      (B.integral L t g : ℂ) := by
  rw [pulled_integral,integral_eq,Complex.ofReal_intCast]


end Branch

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection