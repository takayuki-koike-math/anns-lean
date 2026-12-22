module

public import ANNS.ChapterIII.CurveFlatFactorMetric

/-! # ANNS v1.2 p.516. The tensor product with the metric of the flat line itself -/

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


variable [T2Space X] [ParacompactSpace X] (M F : HolBundle.Object A 1) (d : ℕ)
    (g : M.data.Metric) (v : F.data.Metric)

/-- Use the flat factor itself. -/
def metricMF : (Line.tensor (Line.power M d) F).data.Metric :=
  productMetric (Line.power M d) F (powerMetric M g d) v

theorem chernMF (hv : UnitFrames F v) :
    (metricMF M F d g v).chernReal ⊤ =
      (d:ℝ) • reframe M (Line.tensor (Line.power M d) F) (g.chernReal ⊤) := by
  apply chern_of_weights
  intro a y ha
  obtain ⟨b,hb,he⟩ := powerWeight M g a ha d
  obtain ⟨c,hc,hz⟩ := hv y
  let N := Line.power M d
  refine ⟨combined N F b c,⟨hb,hc⟩,?_⟩
  filter_upwards [he,hz,b.base.isOpen.eventually_mem hb,c.base.isOpen.eventually_mem hc]
    with z hm hu h₁ h₂
  have e := product_weight N F b c (powerMetric M g d) v
    (Line.tensor N F).data.metric_exists.some h₁ h₂
  rw [hm,hu,add_zero] at e
  exact e

variable (u : (Line.tensor (Line.power M d) F).data.Iso K.data)

theorem chernMF_transfer (hv : UnitFrames F v) :
    (transportedMetric u (metricMF M F d g v)).chernReal ⊤ =
      (d:ℝ) • reframe M K (g.chernReal ⊤) := by
  rw [transported_chern,chernMF M F d g v hv,reframe_smul,reframe_trans]

theorem positiveMF_transfer (hd : 0 < d) (hg : g.IsPositive) (hv : UnitFrames F v) :
    (transportedMetric u (metricMF M F d g v)).IsPositive :=
  positive_of_chern K M _ g (s:=(d:ℝ)) (by positivity) hg (chernMF_transfer K M F d g v u hv)

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
