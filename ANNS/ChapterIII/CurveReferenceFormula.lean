module

public import ANNS.ChapterIII.CurveFlatRootForms

/-! # ANNS v1.2 p.516. The flat factor and the metric root in the degree criterion -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation.Hodge
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
open AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) {r d : ℕ}

variable (M : HolBundle.Object A 1)

/-- Everything is stated on the original bundles L, M, F and L^r, for any
choice of identification M^d ⊗ F ≃ L^r. -/
theorem comparison_by_degree (hr : 0 < r) (hd : 0 < d)
    (hM : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ))
    (g : M.data.Metric) (hg : g.IsPositive) :
    let F := flatFactor L M r d
    algebraicDegree b (Line.cl F) = 0 ∧ HasFlatStructure F ∧
      HolBundle.Isomorphic (Line.tensor (Line.power M d) F) (Line.power L r) ∧
      ∃ v : F.data.Metric, UnitFrames F v ∧ v.chernReal ⊤ = 0 ∧
        ∀ u : (Line.tensor (Line.power M d) F).data.Iso (Line.power L r).data,
          let k := transportedMetric u (metricMF M F d g v)
          k.IsPositive ∧ k.chernReal ⊤ = (d:ℝ) • reframe M (Line.power L r) (g.chernReal ⊤) ∧
            ∃! h : L.data.Metric, powerMetric L h r = k ∧ h.IsPositive ∧
              h.chernReal ⊤ = (r:ℝ)⁻¹ • reframe (Line.power L r) L (k.chernReal ⊤) ∧
              h.chernReal ⊤ = ((d:ℝ) / r) • reframe M L (g.chernReal ⊤) := by
  have hf := flatFactor_unitary L M r d b hM hL
  obtain ⟨v,hv⟩ := unit_frames (flatFactor L M r d) hf
  exact ⟨flatFactor_degree L M r d b hM hL,hf,factor_iso L M r d,
    v,hv,unit_chern (flatFactor L M r d) v hv,comparison_for_iso L M g hg hr hd v hv⟩

theorem prescribed_chern (hr : 0 < r) (hd : 0 < d)
    (hM : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ))
    (g : M.data.Metric) (hg : g.IsPositive) :
    HasFlatStructure (flatFactor L M r d) ∧
      ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ =
        ((d : ℝ) / r) • reframe M L (g.chernReal ⊤) := by
  obtain ⟨_,hf,⟨u⟩,_,_,_,e⟩ := comparison_by_degree L b M hr hd hM hL g hg
  obtain ⟨h,⟨_,hp,_,hc⟩,_⟩ := (e u).2.2
  exact ⟨hf,h,hp,hc⟩

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
