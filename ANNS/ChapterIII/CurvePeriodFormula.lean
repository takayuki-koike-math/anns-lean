module

public import ANNS.ChapterIII.CurveOrientedCount
public import ANNS.ChapterIII.CurveOrders
public import ANNS.ChapterIII.CurveRiemannRochFormula

/-! # ANNS III.2, (197). The period form of Riemann–Roch and of the signed sum of orders -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open HolBundle.Presentation.Dolbeault
open Picard.Torus (complexOnO realOnO towerOnO)
attribute [local instance] complexOnO realOnO towerOnO
variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X}

open ANNS.SimplicialStars ANNS.ChapterIII.SurfaceDegree
open ANNS.AlgebraicTopology (SingularCohomology)
variable {ι : Type} (T : Triangulation X ι) [LinearOrder T.Vertex]
    (o : Orientation T.openStar)
attribute [local instance] Triangulation.finite_vertices

open CurveIndex
variable [CompactSpace X] (h : IsComplexSpace A.object)

attribute [local instance] CurveIndex.carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X] (b : A.Pure 1)
open Principal

include b in
theorem point_sum (D : Weil.Divisor A.object) :
    degree T (complexSign T o h) h (lineOf A.manifold D) =
      ∑ x ∈ pointSupport A.manifold (A.pure_iff.mpr b) D,
        order A.manifold (A.pure_iff.mpr b) D x :=
  (exact_count T o h b D).trans (mass_sum A.manifold (A.pure_iff.mpr b) D)

open ANNS.AlgebraicTopology
open scoped ContinuousMap
variable {g : ℕ} (e : X ≃ₕ Cell.Surface.Model g)
include e

theorem canonical_period :
    degree T (complexSign T o h) h (canonicalClass b) = 2 * (g : ℤ) - 2 := by
  rw [oriented_degree T o h b,formula_219 b e]

theorem riemann_roch_period (L : Classes A.object) :
    (hZero A.object L : ℤ) - hZero A.object (canonicalClass b - L) =
      degree T (complexSign T o h) h L + 1 - g := by
  rw [oriented_degree T o h b,formula_220 b e]

theorem riemann_roch_curvature (L : Object A 1) (a : L.data.Metric) :
    (hZero A.object (Line.cl L) : ℝ) - hZero A.object (@Sub.sub (Classes A.object) _ (canonicalClass b) (Line.cl L)) =
      realIntegral T (complexSign T o h) L (a.realClass ⊤) + 1 - g := by
  rw [formula_196 T _ h]
  exact_mod_cast riemann_roch_period T o h b e (Line.cl L)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve