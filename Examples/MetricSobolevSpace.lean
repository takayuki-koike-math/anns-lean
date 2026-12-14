import ANNS

/-! Consumer checks: geometric metrics and densities give the same completed L² space. -/
noncomputable section
open ANNS Set Function Bundle MeasureTheory
open scoped ContDiff Manifold

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g h : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ σ : C.PositiveChartDensity)

example : C.MetricL2Space P g ρ ≃L[ℂ] C.SobolevSpace P 0 := C.metricSobolevEquiv P g ρ

example : C.MetricL2Space P g ρ ≃L[ℂ] C.MetricL2Space P h σ := C.metricChangeEquiv P g ρ h σ

example (f : C.compatible) :
    C.metricChangeEquiv P g ρ h σ (C.metricInclusion P g ρ f)=C.metricInclusion P h σ f :=
  C.metricChangeEquiv_inclusion P g ρ h σ f

example (f s : C.compatible) :
    inner ℂ (C.metricInclusion P g ρ f) (C.metricInclusion P g ρ s)=C.sobolevMetricInner P g ρ f s :=
  C.metricInclusion_inner P g ρ f s

example : ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ f : C.compatible,
    C.sobolevMetricNorm P g ρ f ≤ c*‖C.sobolevInclusion P 0 f‖ ∧
    ‖C.sobolevInclusion P 0 f‖ ≤ d*C.sobolevMetricNorm P g ρ f :=
  C.sobolevMetricNorm_comparison P g ρ

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

example : C.MetricL2Space P g ρ ≃L[ℂ] C.LocalL2Space volume P := C.metricLocalL2Equiv P g ρ

example (f : C.compatible) :
    C.metricLocalL2Equiv P g ρ (C.metricInclusion P g ρ f)=C.smoothLocalL2Inclusion P volume f :=
  C.metricLocalL2Equiv_inclusion P g ρ f
