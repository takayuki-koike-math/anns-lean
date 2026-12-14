module

public import ANNS.ChapterI.SobolevMetricInner
public import ANNS.ChapterI.SobolevChoiceEquivalence

/-! # The Hilbert completion of the actual metric integral

A type copy keeps this integral norm distinct from the Fréchet topology
of smooth sections. The identity into the coordinate pre-Hilbert space
is a continuous linear equivalence by the previously proved estimates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical ComplexConjugate

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

def MetricPreHilbert
    (_P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (_g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (_ρ : C.PositiveChartDensity) : Type _ := C.compatible

instance : AddCommGroup (C.MetricPreHilbert P g ρ) := inferInstanceAs (AddCommGroup C.compatible)
instance : Module ℂ (C.MetricPreHilbert P g ρ) := inferInstanceAs (Module ℂ C.compatible)

def metricSmoothEquiv : C.compatible ≃ₗ[ℂ] C.MetricPreHilbert P g ρ := LinearEquiv.refl ℂ _

instance metricInnerCore : InnerProductSpace.Core ℂ (C.MetricPreHilbert P g ρ) where
  inner f h := C.sobolevMetricInner P g ρ f h
  conj_inner_symm := C.sobolevMetricInner_conj P g ρ
  re_inner_nonneg f := by
    change 0 ≤ (C.sobolevMetricInner P g ρ f f).re
    rw [C.sobolevMetricInner_re P g ρ]
    exact C.sobolevMetricEnergy_nonneg P g ρ f
  add_left := C.sobolevMetricInner_add P g ρ
  smul_left f h c := C.sobolevMetricInner_smul P g ρ c f h
  definite := C.sobolevMetricInner_definite P g ρ

instance : NormedAddCommGroup (C.MetricPreHilbert P g ρ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (C.MetricPreHilbert P g ρ) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (C.MetricPreHilbert P g ρ))

theorem metricSmoothEquiv_norm (f : C.compatible) :
    ‖C.metricSmoothEquiv P g ρ f‖=C.sobolevMetricNorm P g ρ f := by
  change Real.sqrt (C.sobolevMetricInner P g ρ f f).re=Real.sqrt (C.sobolevMetricEnergy P g ρ f)
  rw [C.sobolevMetricInner_re P g ρ]

def metricCoordinatePreEquiv : C.MetricPreHilbert P g ρ ≃ₗ[ℂ] C.SobolevPreHilbert P 0 :=
  (C.metricSmoothEquiv P g ρ).symm.trans (C.sobolevSectionEquiv P 0)

theorem metricCoordinatePreEquiv_smooth (f : C.compatible) :
    C.metricCoordinatePreEquiv P g ρ (C.metricSmoothEquiv P g ρ f)=C.sobolevSection P 0 f := rfl

def metricCoordinatePreContinuousEquiv : C.MetricPreHilbert P g ρ ≃L[ℂ] C.SobolevPreHilbert P 0 where
  toLinearEquiv := C.metricCoordinatePreEquiv P g ρ
  continuous_toFun := by
    obtain ⟨c,d,hc,hd,hb⟩ := C.sobolevMetricNorm_comparison P g ρ
    apply ((C.metricCoordinatePreEquiv P g ρ).toLinearMap.mkContinuous d ?_).continuous
    intro u
    obtain ⟨f,rfl⟩ := (C.metricSmoothEquiv P g ρ).surjective u
    change ‖C.metricCoordinatePreEquiv P g ρ (C.metricSmoothEquiv P g ρ f)‖ ≤ _
    rw [C.metricCoordinatePreEquiv_smooth P g ρ,C.metricSmoothEquiv_norm P g ρ]
    change ‖C.sobolevJetLM P 0 f‖ ≤ d*C.sobolevMetricNorm P g ρ f
    simpa only [sobolev_norm_eq] using (hb f).2
  continuous_invFun := by
    obtain ⟨c,d,hc,hd,hb⟩ := C.sobolevMetricNorm_comparison P g ρ
    apply ((C.metricCoordinatePreEquiv P g ρ).symm.toLinearMap.mkContinuous c ?_).continuous
    intro u
    obtain ⟨f,rfl⟩ := (C.sobolevSection_bijective P 0).2 u
    change ‖(C.metricCoordinatePreEquiv P g ρ).symm (C.sobolevSection P 0 f)‖ ≤ _
    rw [← C.metricCoordinatePreEquiv_smooth P g ρ,LinearEquiv.symm_apply_apply,C.metricSmoothEquiv_norm P g ρ,
      C.metricCoordinatePreEquiv_smooth P g ρ]
    change C.sobolevMetricNorm P g ρ f ≤ c*‖C.sobolevJetLM P 0 f‖
    simpa only [sobolev_norm_eq] using (hb f).1

abbrev MetricL2Space := UniformSpace.Completion (C.MetricPreHilbert P g ρ)

def metricInclusion : C.compatible →ₗ[ℂ] C.MetricL2Space P g ρ :=
  (UniformSpace.Completion.toComplₗᵢ : C.MetricPreHilbert P g ρ →ₗᵢ[ℂ] C.MetricL2Space P g ρ).toLinearMap.comp
    (C.metricSmoothEquiv P g ρ).toLinearMap

theorem metricInclusion_norm (f : C.compatible) :
    ‖C.metricInclusion P g ρ f‖=C.sobolevMetricNorm P g ρ f := by
  change ‖((C.metricSmoothEquiv P g ρ f : C.MetricPreHilbert P g ρ) : C.MetricL2Space P g ρ)‖=_
  exact ((UniformSpace.Completion.toComplₗᵢ : C.MetricPreHilbert P g ρ →ₗᵢ[ℂ] C.MetricL2Space P g ρ).norm_map
    (C.metricSmoothEquiv P g ρ f)).trans (C.metricSmoothEquiv_norm P g ρ f)

theorem metricInclusion_inner (f h : C.compatible) :
    inner ℂ (C.metricInclusion P g ρ f) (C.metricInclusion P g ρ h)=C.sobolevMetricInner P g ρ f h :=
  UniformSpace.Completion.inner_coe _ _

theorem metricInclusion_injective : Injective (C.metricInclusion P g ρ) :=
  (UniformSpace.Completion.coe_injective (C.MetricPreHilbert P g ρ)).comp (C.metricSmoothEquiv P g ρ).injective

theorem metricInclusion_dense : DenseRange (C.metricInclusion P g ρ) :=
  UniformSpace.Completion.denseRange_coe.comp (C.metricSmoothEquiv P g ρ).surjective.denseRange
    (UniformSpace.Completion.continuous_coe (C.MetricPreHilbert P g ρ))

end ANNS.SmoothBundle.CoordinateCover
