module

public import ANNS.ChapterIII.CurveChangeDegree
public import ANNS.ChapterIII.IntersectionCurvature
public import ANNS.ChapterIII.IntersectionCycleIntegral

/-! # ANNS III.2.142. Simultaneous independence of resolutions, triangulations and metrics -/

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

open HolBundle
variable (h : IsComplexManifold R) (b : PureDim R 2)

theorem number_independent (c : Curve R Z) (r r' : Sources R Z) :
    number c h b r = number c h b r' := by
  apply Finset.sum_congr rfl
  intro P _
  exact Branch.resolved_degree h b (primeOf c h b P) (compact_component c P) (r P) (r' P)

theorem degree_independent (r r' : Resolver R) :
    componentDegree h b r = componentDegree h b r' := by
  funext P
  rw [componentDegree,componentDegree]
  split
  · exact Branch.resolved_degree h b P _ _ _
  rfl

theorem linePair_independent (r r' : Resolver R) :
    linePair h b r = linePair h b r' := by
  rw [linePair,linePair,degree_independent h b r r']

theorem pair_independent (r r' : Resolver R) : pair h b r = pair h b r' := by
  apply AddMonoidHom.ext
  intro D
  change (linePair h b r D).comp _ = (linePair h b r' D).comp _
  rw [linePair_independent h b r r']

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {Z₀ : Set X} (c : Curve A.object Z₀)
    (a : A.Pure 2) (r r' : Sources A.object Z₀) (L : HolBundle.Object A 1)

theorem period_independent (t : Triangulations c a r) (t' : Triangulations c a r')
    (g g' : L.data.Metric) : curvatureSum c a r L t g = curvatureSum c a r' L t' g' := by
  rw [formula_199,formula_199,intersection,intersection,
    number_independent A.manifold (A.pure_iff.mpr a) c r r']

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection