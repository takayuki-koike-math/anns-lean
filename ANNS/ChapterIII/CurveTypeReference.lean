module

public import ANNS.ChapterIII.CurveUniformizedMetric

/-! # ANNS v1.2 pp.516–517, III.2.177–178. Construction of the flat factor and the metric root after uniformization -/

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


variable (w : Model A) (L : HolBundle.Object A 1) {d : ℕ}

/-- The number, the line and the metric in the comparison are fixed for the
entire surface. The trivializations of the flat factor need no compatibility
with the choice of isomorphism used to transfer the product metric. -/
theorem reference_comparison (hd : 0 < d)
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    let r := number (genus A)
    let M := reference b w
    let g := referenceMetric b w
    let F := flatFactor L M r d
    algebraicDegree b (Line.cl F) = 0 ∧ HasFlatStructure F ∧
      HolBundle.Isomorphic (Line.tensor (Line.power M d) F) (Line.power L r) ∧
      ∃ v : F.data.Metric, UnitFrames F v ∧ v.chernReal ⊤ = 0 ∧
        ∀ u : (Line.tensor (Line.power M d) F).data.Iso (Line.power L r).data,
          let k := transportedMetric u (metricMF M F d g v)
          k.IsPositive ∧ k.chernReal ⊤ = (d:ℝ) • reframe M (Line.power L r) (g.chernReal ⊤) ∧
            ∃! h : L.data.Metric, powerMetric L h r = k ∧ h.IsPositive ∧
              h.chernReal ⊤ = (r:ℝ)⁻¹ • reframe (Line.power L r) L (k.chernReal ⊤) ∧
              h.chernReal ⊤ = ((d:ℝ) / r) • reframe M L (g.chernReal ⊤) :=
  comparison_by_degree L b (reference b w) (number_pos _) hd (reference_degree b w) hL
    (referenceMetric b w) (reference_positive b w)

theorem metric_of_degree (hd : 0 < d) (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L (reference b w) (number (genus A)) d) ∧
    ∃ h : L.data.Metric, h.IsPositive ∧
      h.chernReal ⊤ = ((d:ℝ) / number (genus A)) •
        reframe (reference b w) L ((referenceMetric b w).chernReal ⊤) := by
  obtain ⟨_,hf,⟨u⟩,_,_,_,e⟩ := reference_comparison b w L hd hL
  obtain ⟨h,⟨_,hp,_,hc⟩,_⟩ := (e u).2.2
  exact ⟨hf,h,hp,hc⟩

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
