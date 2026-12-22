module

public import ANNS.ChapterIII.KodairaMetricTransfer
public import ANNS.ChapterIII.KodairaRoot

/-! # ANNS v1.2, III.2.177. The metric on a positive power tensored with a flat line

The factor with unitary transition maps has zero weight in its unitary
frames. The product metric is transported across a given bundle isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 310000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open KodairaEmbedding KodairaEmbedding.MetricTransfer Atlas
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff ComplexOrder

variable {X : Type} [TopologicalSpace X] {A : Atlas X}

section
variable {P L : HolBundle.Object A 1} (u : P.data.Iso L.data) (h : P.data.Metric)

/-- Keep all squared lengths in the frames sent by the isomorphism. -/
def transportedNorm : Presentation.Metric.NormData L.data P.data.Display where
  chart := send u
  value := h.lengthSq
  cover x := P.data.displays_cover x
  pos a _ hx := h.lengthSq_pos a hx
  smooth a := h.smooth_lengthSq a
  change a b x ha hb := by
    rw [send_change u a b ha hb]
    exact h.lengthSq_change a b ha

def transportedMetric : L.data.Metric := (transportedNorm u h).metric

theorem transported_weight (a : P.data.Display) {x : X} (hx : x ∈ a.base) :
    (transportedMetric u h).weight (send u a) x = h.weight a x :=
  congrArg (fun t ↦ -Real.log t) ((transportedNorm u h).length a hx)

theorem transported_positive (hh : h.IsPositive) : (transportedMetric u h).IsPositive := by
  apply (positive_iff_displays _).mpr
  apply (Presentation.Metric.positive_iff_cover _).mpr
  intro x
  obtain ⟨a,ha⟩ := P.data.displays_cover x
  refine ⟨send u a,ha,?_⟩
  have hy := (h.strict_iff_curvature a).mpr ((positive_iff_displays h).mp hh a) _ ha
  unfold StrictPshAt StrictIn at *
  apply hy.congr
  filter_upwards [((A.chart x).e.tendsto_symm (A.mem x)).eventually
    (a.base.isOpen.eventually_mem ha)] with t ht
  exact congrArg (fun r : ℝ ↦ (r : WithBot ℝ)) (transported_weight u h a ht).symm

end

section
variable [T2Space X] [ParacompactSpace X]
    (M Q : HolBundle.Object A 1) (g : M.data.Metric) (v : Q.data.IsUnitaryFlat)
    (d : ℕ)

def twistMetric : (Line.tensor (Line.power M d) Q).data.Metric :=
  productMetric (Line.power M d) Q (powerMetric M g d) v.metric

theorem twist_weight (a : M.data.Display) {x : X} (hx : x ∈ a.base) :
    ∃ c : (Line.tensor (Line.power M d) Q).data.Display, x ∈ c.base ∧
      (twistMetric M Q g v d).weight c =ᶠ[𝓝 x] (d : ℝ) • g.weight a := by
  obtain ⟨p,hp,he⟩ := powerWeight M g a hx d
  obtain ⟨q,hq,hz⟩ := zeroWeight Q v x
  let N := Line.power M d
  refine ⟨combined N Q p q,⟨hp,hq⟩,?_⟩
  filter_upwards [he,hz,p.base.isOpen.eventually_mem hp,q.base.isOpen.eventually_mem hq]
    with y hy h0 h1 h2
  have e := product_weight N Q p q (powerMetric M g d) v.metric
    (Line.tensor N Q).data.metric_exists.some h1 h2
  rw [hy,h0,add_zero] at e
  exact e

theorem twist_positive (hd : 0 < d) (hg : g.IsPositive) :
    (twistMetric M Q g v d).IsPositive := by
  apply (positive_iff_displays _).mpr
  apply (Presentation.Metric.positive_iff_cover _).mpr
  intro x
  obtain ⟨a,ha⟩ := M.data.displays_cover x
  obtain ⟨c,hc,he⟩ := twist_weight M Q g v d a ha
  refine ⟨c,hc,?_⟩
  have hh := (g.strict_iff_curvature a).mpr ((positive_iff_displays g).mp hg a) _ ha
  have hs := strict_scale (weight_smooth M a g ha) hh (show 0 < (d : ℝ) by positivity)
  unfold StrictPshAt StrictIn at *
  apply hs.congr
  filter_upwards [((A.chart x).e.tendsto_symm (A.mem x)).eventually he] with t ht
  exact congrArg (fun r : ℝ ↦ (r : WithBot ℝ)) ht.symm

end
end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
