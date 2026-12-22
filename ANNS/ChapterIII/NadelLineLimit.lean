module

public import ANNS.ChapterIII.NadelChartLine

/-! # ANNS III.2.134. Decreasing smooth weights give increasing line metrics with the same limit -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
variable (a : P.Display) (ha : ∀ y,y ∈ a.base)

variable {F : ℕ → H a.dim → ℝ} (hf : ∀ j,ContDiffOn ℝ ∞ (F j) a.domain)
    (s : P.SingularMetric)

theorem chart_ratio (i j : ℕ) (y : X) :
    (chartLine a ha (F i) (hf i)).ratio (chartLine a ha (F j) (hf j)) y =
      Real.exp (-(F j (a.e y))) / Real.exp (-(F i (a.e y))) := by
  rw [HolBundle.Presentation.Metric.ratio_apply _ _ a (ha y),chart_length,chart_length]

theorem weight_limit (i : ℕ) (y : X) :
    bundleWeight (chartLine a ha (F i) (hf i)) s y =
      Real.exp (-s.weight a y) / Real.exp (-F i (a.e y)) := by
  have he := s.rebase_weight a (chartLine a ha (F i) (hf i)) (ha y)
  change (s.rebase _).correction y + (chartLine a ha (F i) (hf i)).weight a y =
    s.weight a y at he
  rw [chart_weight] at he
  rw [bundleWeight,← Real.exp_sub,← he]
  ring_nf

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b)

theorem increasing_metrics (hm : ∀ z ∈ a.domain, Antitone (fun i ↦ F i z))
    (hl : ∀ᵐ y ∂dV g, Tendsto (fun i ↦ Real.exp (-F i (a.e y)))
      atTop (𝓝 (Real.exp (-s.weight a y)))) :
    IncreasesTo g (fun j ↦ chartLine a ha (F j) (hf j)) s := by
  constructor
  · intro i j hij y
    rw [chart_ratio]
    exact div_le_one_of_le₀ (Real.exp_le_exp.mpr
      (neg_le_neg (hm _ (a.to_domain (ha y)) hij))) (Real.exp_pos _).le
  filter_upwards [hl] with y hy
  simp only [chart_ratio,weight_limit]
  exact hy.div_const _

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
