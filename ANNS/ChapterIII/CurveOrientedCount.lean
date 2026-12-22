module

public import ANNS.ChapterIII.CurvePositiveSign
public import ANNS.ChapterIII.DivisorGlobalLog

/-! # ANNS III.2, (197). Signed point orders and the curvature pairing for the canonical meromorphic section -/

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

/-- The orientation is normalized intrinsically by the positive index of a
simple zero. Input signs inconsistent with this convention are reversed. -/
def complexSign : Orientation T.openStar :=
  if PositiveSign T o h then o else reverse T o

include b in
theorem positive : PositiveSign T (complexSign T o h) h := by
  unfold complexSign
  split
  · assumption
  exact (reverse_iff T o h b).mpr (by assumption)

theorem oriented_degree (L : Classes A.object) :
    degree T (complexSign T o h) h L = algebraicDegree b L :=
  (sign_iff T _ h b).mp (positive T o h b) L

include b in
theorem exact_count (D : Weil.Divisor A.object) :
    degree T (complexSign T o h) h (lineOf A.manifold D) =
      ∑ P ∈ points D,D.val P :=
  formula_197 T _ h b (positive T o h b) D

open DivisorMetric (divisorBundle)

include b in
theorem formula_197_curvature (D : Weil.Divisor A.object)
    (g : (divisorBundle D).data.Metric) :
    realIntegral T (complexSign T o h) (divisorBundle D) (g.realClass ⊤) =
      ((∑ P ∈ points D,D.val P : ℤ) : ℝ) := by
  have hd : Line.cl (divisorBundle D) = lineOf A.manifold D := (lineOf_bundle A D).symm
  rw [formula_196 T _ h,hd,exact_count T o h b]

include b T o in
theorem exact_kernel : (algebraicDegree b).ker = Pic0 h := by
  rw [← kernel T (complexSign T o h) h]
  exact congrArg AddMonoidHom.ker (AddMonoidHom.ext (fun L => (oriented_degree T o h b L).symm))

include T o h in
theorem degree_flat (L : HolBundle.Object A 1) :
    Potentials.FlatLines.HasFlatStructure L ↔ algebraicDegree b (Line.cl L) = 0 := by
  rw [flat_iff_degree T (complexSign T o h) b h,oriented_degree T o h b]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve