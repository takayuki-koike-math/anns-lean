module

public import ANNS.ChapterI.EllipticChartProduct
public import ANNS.ChapterI.EllipticCoordinateDescent
public import ANNS.ChapterI.HodgeDagger

/-! # Local integration by parts when the output is specified only on an open set containing the test support
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate

theorem coordinate_zero_outside (f : C.compatible) (j : C.Index)
    {y : Chart n} (hy : y ∉ (C.chart j).target) : C.coordinateValue f j y = 0 :=
  funext fun i ↦ (f.val j i).property.2 _ hy

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n μ)
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

include hμ in
theorem paired_chart_right (j : C.Index) (s t : C.compatible) (u : Chart n → Fiber r)
    (h : C.TestOn (C.chart j).source s ∨ C.TestOn (C.chart j).source t)
    (he : EqOn (C.coordinateValue t j) u (C.chart j).target) :
    C.paired g μ s t =
      ∫ y,gramPair (C.metricBlock g C.canonicalDensity j y)
        (C.coordinateValue s j y) (u y) := by
  rw [C.paired_chart g hμ j s t h]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ (C.chart j).target
  · rw [he hy]
  rw [C.coordinate_zero_outside s j hy]
  simp [gramPair]

include hμ in
theorem paired_chart_left (j : C.Index) (s t : C.compatible) (u : Chart n → Fiber r)
    (h : C.TestOn (C.chart j).source s ∨ C.TestOn (C.chart j).source t)
    (he : ∀ y ∈ (C.chart j).target,C.coordinateValue t j y ≠ 0 → C.coordinateValue s j y = u y) :
    C.paired g μ s t =
      ∫ y,gramPair (C.metricBlock g C.canonicalDensity j y) (u y)
        (C.coordinateValue t j y) := by
  rw [C.paired_chart g hμ j s t h]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hz : C.coordinateValue t j y = 0
  · rw [hz,gramPair_zero,gramPair_zero]
  rw [he y (Classical.byContradiction fun hn ↦ hz (C.coordinate_zero_outside t j hn)) hz]

end ANNS.SmoothBundle.CoordinateCover
