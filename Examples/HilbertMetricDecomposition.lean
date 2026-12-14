module

import ANNS.ChapterI.MetricEllipticDecomposition

/-! I.8.35. The metric inner product, handed to the adjoint test without changing the differential operator. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Topology Bundle MeasureTheory TopologicalSpace ANNS SmoothBundle SmoothBundle.CoordinateCover
open scoped ContDiff Manifold

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

    {m : ℕ} (Q : C.DifferentialOperator m)

example (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0)
    (hr : C.SobolevSmoothRegularity P Q)
    (hs : (C.metricRealization P g ρ Q).adjoint = C.metricRealization P g ρ Q) :
    IsCompl Q.map.ker Q.map.range ∧
    ∀ u ∈ Q.map.ker, ∀ v ∈ Q.map.range, C.sobolevMetricInner P g ρ u v = 0 :=
  (C.metricSmooth_decomposition P g ρ Q hm he hr hs).2

#check EllipticEstimate.selfAdjoint_iff_weakKernel
#check SmoothBundle.CoordinateCover.metricAdjoint_criterion
