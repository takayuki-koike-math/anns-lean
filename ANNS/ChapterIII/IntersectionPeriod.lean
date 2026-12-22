module

public import ANNS.ChapterIII.IntersectionBranch
public import ANNS.ChapterIII.CurveOrientedCount

/-! # ANNS III.2.142. Evaluation of the normalized curvature on one smooth branch -/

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
variable (B : Branch R)

open HolBundle Picard.Curve
open ANNS.SimplicialStars ANNS.ChapterIII.SurfaceDegree

abbrev space := example_2_31_i B.atlas.manifold

/-- Ordered stars with the two-dimensional closed-surface incidence conditions. -/
structure Triangles (B : Branch R) where
  ι : Type
  T : Triangulation B.Y ι
  order : LinearOrder T.Vertex
  o : let _ := order; Orientation T.openStar

attribute [instance] Triangles.order
variable (t : B.Triangles)

def orientation := complexSign t.T t.o B.space

def period (L : HolBundle.Object B.atlas 1) (g : L.data.Metric) : ℝ :=
  realIntegral t.T (B.orientation t) L (g.realClass ⊤)

theorem period_eq (L : HolBundle.Object B.atlas 1) (g : L.data.Metric) :
    B.period t L g = (algebraicDegree B.pure (Line.cl L) : ℝ) := by
  rw [period,orientation,formula_196 t.T _ B.space,oriented_degree t.T t.o B.space B.pure]

theorem period_on_restriction (L : Picard.Classes R) (M : HolBundle.Object B.atlas 1)
    (hm : Picard.c1 B.space (Line.cl M) = Picard.c1 B.space (restrictLine B.map L))
    (g : M.data.Metric) : B.period t M g = (B.degree L : ℝ) := by
  rw [period_eq,degree_eq]
  exact congrArg Int.cast (topological_invariant B.space (algebraicDegree B.pure)
    ((Picard.c1_eq_iff B.space _ _).mp hm))

end Branch

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection