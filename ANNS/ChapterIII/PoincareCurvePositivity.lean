module

public import ANNS.ChapterIII.PoincareCurveDegree
public import ANNS.ChapterIII.CurveReferencePositivity
public import ANNS.ChapterIII.CurveProjectivityByMetrics

/-! # ANNS v1.2 p.516. The reference bundle in the hyperbolic case -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ComplexTangent Atlas Tangent FubiniStudy HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder
open CanonicalCoordinates

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    [ConnectedSpace X] (a : A.Pure 1)
    {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.CurveIndex CurveIntegration
open HolBundle.Presentation.Hodge
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]


open AnalyticGeometry.Potentials.FlatLines
open ANNS.Projective
open scoped LinearAlgebra.Projectivization

/-- The flat factor and the metric obtained from the Poincaré metric,
with the exact ratio d / (2g − 2) in the curvature formula. -/
theorem disk_positive (L : HolBundle.Object A 1) {d : ℕ} (hd : 0 < d)
    (hL : algebraicDegree a (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L (canonical a) (2 * genus A - 2) d) ∧
    ∃ h : L.data.Metric, h.IsPositive ∧ ∀ x, centralCurvature h a x =
      ((d : ℝ) / (2 * (genus A : ℝ) - 2)) • centralCurvature (canonicalMetric a hp u) a x := by
  obtain ⟨he,hr,hg⟩ := disk_reference_nat a hp u
  have e : ((2 * genus A - 2 : ℕ) : ℝ) = 2 * (genus A : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  simpa only [e] using CurveReference.prescribed_curvature a L (canonical a)
    (canonicalMetric a hp u) hg hr hd he hL

include a hp u in
theorem disk_projective :
    (∃ n : ℕ, ∃ F : X → ℙ ℂ (H (n+1)), A.ProperEmbedding (ProjectiveAtlas.standard n) F) ∧
      ∀ L : HolBundle.Object A 1,
        (∃ h : L.data.Metric, h.IsPositive) ↔ 0 < algebraicDegree a (Line.cl L) := by
  have hg := positive_original a hp u
  refine ⟨embedding_of_metric (canonical a) (canonicalMetric a hp u) hg,fun L ↦ ?_⟩
  exact ⟨(positive_iff_degree_by_curvature a L).mp,
    positive_of_reference a L (canonical a) (canonicalMetric a hp u) hg⟩

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
