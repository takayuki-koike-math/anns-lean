module

public import ANNS.ChapterI.SobolevMetricCompletion

/-! # Simultaneous changes of charts, partition, Hermitian metric and density -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C D : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (Q : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (D.chart j).source))
    (g h : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
    (ρ : C.PositiveChartDensity) (σ : D.PositiveChartDensity)

def metricChoiceEquiv : C.MetricL2Space P g ρ ≃L[ℂ] D.MetricL2Space Q h σ :=
  (C.metricSobolevEquiv P g ρ).trans ((C.sobolevChoiceEquiv D P Q 0).trans (D.metricSobolevEquiv Q h σ).symm)

theorem metricChoiceEquiv_inclusion (f : C.compatible) :
    C.metricChoiceEquiv D P Q g h ρ σ (C.metricInclusion P g ρ f)=
      D.metricInclusion Q h σ (C.changeCover D f) := by
  change (D.metricSobolevEquiv Q h σ).symm
    (C.sobolevChoiceEquiv D P Q 0 (C.metricSobolevEquiv P g ρ (C.metricInclusion P g ρ f)))=_
  rw [C.metricSobolevEquiv_inclusion P g ρ,C.sobolevChoiceEquiv_inclusion D P Q,
    ← D.metricSobolevEquiv_inclusion Q h σ,ContinuousLinearEquiv.symm_apply_apply]

end ANNS.SmoothBundle.CoordinateCover
