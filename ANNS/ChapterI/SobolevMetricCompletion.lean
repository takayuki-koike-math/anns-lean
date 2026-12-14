module

public import ANNS.ChapterI.SobolevMetricHilbert
public import ANNS.ChapterI.SobolevLocalL2Equivalence

/-! # Metric, chart and measurable-quotient L² spaces coincide

Every equivalence extends the identity on actual smooth sections. The
integral metric and density need only be continuous and positive definite.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

def metricToSobolev : C.MetricL2Space P g ρ →L[ℂ] C.SobolevSpace P 0 :=
  (C.metricCoordinatePreContinuousEquiv P g ρ).toContinuousLinearMap.completion

def sobolevToMetric : C.SobolevSpace P 0 →L[ℂ] C.MetricL2Space P g ρ :=
  (C.metricCoordinatePreContinuousEquiv P g ρ).symm.toContinuousLinearMap.completion

theorem metricToSobolev_inclusion (f : C.compatible) :
    C.metricToSobolev P g ρ (C.metricInclusion P g ρ f)=C.sobolevInclusion P 0 f := by
  change (C.metricCoordinatePreContinuousEquiv P g ρ).toContinuousLinearMap.completion
    ↑(C.metricSmoothEquiv P g ρ f)=↑(C.sobolevSection P 0 f)
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

theorem sobolevToMetric_inclusion (f : C.compatible) :
    C.sobolevToMetric P g ρ (C.sobolevInclusion P 0 f)=C.metricInclusion P g ρ f := by
  change (C.metricCoordinatePreContinuousEquiv P g ρ).symm.toContinuousLinearMap.completion
    ↑(C.sobolevSection P 0 f)=↑(C.metricSmoothEquiv P g ρ f)
  rw [ContinuousLinearMap.completion_apply_coe]
  apply congrArg ((↑) : C.MetricPreHilbert P g ρ → C.MetricL2Space P g ρ)
  exact (C.metricCoordinatePreEquiv P g ρ).symm_apply_eq.mpr rfl

theorem metricToSobolev_left_inverse : LeftInverse (C.sobolevToMetric P g ρ) (C.metricToSobolev P g ρ) := by
  intro u
  refine (C.metricInclusion_dense P g ρ).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  rw [C.metricToSobolev_inclusion P g ρ,C.sobolevToMetric_inclusion P g ρ]

theorem metricToSobolev_right_inverse : RightInverse (C.sobolevToMetric P g ρ) (C.metricToSobolev P g ρ) := by
  intro u
  refine (C.sobolevInclusion_dense P 0).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  rw [C.sobolevToMetric_inclusion P g ρ,C.metricToSobolev_inclusion P g ρ]

def metricSobolevEquiv : C.MetricL2Space P g ρ ≃L[ℂ] C.SobolevSpace P 0 where
  toLinearEquiv :=
    { (C.metricToSobolev P g ρ).toLinearMap with
      invFun := C.sobolevToMetric P g ρ
      left_inv := C.metricToSobolev_left_inverse P g ρ
      right_inv := C.metricToSobolev_right_inverse P g ρ }
  continuous_toFun := (C.metricToSobolev P g ρ).continuous
  continuous_invFun := (C.sobolevToMetric P g ρ).continuous

theorem metricSobolevEquiv_inclusion (f : C.compatible) :
    C.metricSobolevEquiv P g ρ (C.metricInclusion P g ρ f)=C.sobolevInclusion P 0 f :=
  C.metricToSobolev_inclusion P g ρ f

def metricChangeEquiv (h : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (σ : C.PositiveChartDensity) :
    C.MetricL2Space P g ρ ≃L[ℂ] C.MetricL2Space P h σ :=
  (C.metricSobolevEquiv P g ρ).trans (C.metricSobolevEquiv P h σ).symm

theorem metricChangeEquiv_inclusion (h : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
    (σ : C.PositiveChartDensity) (f : C.compatible) :
    C.metricChangeEquiv P g ρ h σ (C.metricInclusion P g ρ f)=C.metricInclusion P h σ f := by
  change (C.metricSobolevEquiv P h σ).symm
    (C.metricSobolevEquiv P g ρ (C.metricInclusion P g ρ f))=_
  rw [C.metricSobolevEquiv_inclusion P g ρ,← C.metricSobolevEquiv_inclusion P h σ,
    ContinuousLinearEquiv.symm_apply_apply]

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

def metricLocalL2Equiv : C.MetricL2Space P g ρ ≃L[ℂ] C.LocalL2Space volume P :=
  (C.metricSobolevEquiv P g ρ).trans (C.sobolevLocalL2Equiv P).toContinuousLinearEquiv

theorem metricLocalL2Equiv_inclusion (f : C.compatible) :
    C.metricLocalL2Equiv P g ρ (C.metricInclusion P g ρ f)=C.smoothLocalL2Inclusion P volume f := by
  change C.sobolevLocalL2Equiv P (C.metricSobolevEquiv P g ρ (C.metricInclusion P g ρ f))=_
  rw [C.metricSobolevEquiv_inclusion P g ρ,C.sobolevLocalL2Equiv_inclusion P]

end ANNS.SmoothBundle.CoordinateCover
