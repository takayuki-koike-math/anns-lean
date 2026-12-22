module

public import ANNS.ChapterIII.CurveModelKodaira

/-! # ANNS v1.2 pp.516–517, III.2.177–178. Projectivity and positivity via the uniformization models -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveUniformization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open WeierstrassPlane
open ANNS.ChapterIII.FiberExpansion
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}

open Atlas Tangent CurveReference CurveIntegration
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)

open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry.Potentials.FlatLines


/-- The model of the cover, M, its positive metric and r are all outputs.
The same M works for every L and for the complete linear systems. -/
theorem common_reference :
    ∃ w : Model A,
      0 < number (genus A) ∧
      algebraicDegree b (Line.cl (reference b w)) = (number (genus A) : ℤ) ∧
      (referenceMetric b w).IsPositive ∧
      (∀ L : HolBundle.Object A 1, Prescribed b w L ↔ 0 < algebraicDegree b (Line.cl L)) ∧
      ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, System (reference b w) m := by
  obtain ⟨w⟩ := uniformized b
  exact ⟨w,number_pos _,reference_degree b w,reference_positive b w,prescribed_iff b w,
    reference_systems b w⟩

/-- III.2.177, from the three branches, the flat factor, (196) and III.2.136. -/
theorem via_uniformization :
    (∃ n : ℕ, ∃ F : X → ℙ ℂ (H (n+1)), A.ProperEmbedding (standard n) F) ∧
    ∀ L : HolBundle.Object A 1, (∃ h : L.data.Metric, h.IsPositive) ↔
      0 < algebraicDegree b (Line.cl L) := by
  obtain ⟨w⟩ := uniformized b
  obtain ⟨_,n,_,F,_,_,hF,_⟩ := reference_embedding b w
  exact ⟨⟨n,F,hF⟩,metric_iff b w⟩

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
