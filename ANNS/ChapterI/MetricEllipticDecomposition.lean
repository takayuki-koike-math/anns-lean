module

public import ANNS.ChapterI.SobolevHilbertDecomposition
public import ANNS.ChapterI.SobolevMetricCompletion

/-! # ANNS I.8.35 — the actual Hermitian and density weighted L² completion

The metric is not assumed to preserve the partition norm. Orthogonality
is stated with the integrated Hermitian product, while the estimate is
transported from the original Sobolev scale.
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

def metricRealization : Operator.Map (C.MetricL2Space P g ρ) (C.MetricL2Space P g ρ) :=
  C.hilbertRealization P (C.metricSobolevEquiv P g ρ).symm Q

theorem metricAdjoint_criterion (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0)
    (hs : ∀ f h, C.sobolevMetricInner P g ρ (Q.map f) h = C.sobolevMetricInner P g ρ f (Q.map h)) :
    (C.metricRealization P g ρ Q).adjoint = C.metricRealization P g ρ Q ↔
      ∀ y, (∀ f, inner ℂ (C.metricInclusion P g ρ (Q.map f)) y = 0) →
        y ∈ range (C.hilbertDomainMap P (C.metricSobolevEquiv P g ρ).symm m) := by
  have h (f : C.compatible) : (C.metricSobolevEquiv P g ρ).symm (C.sobolevInclusion P 0 f) =
      C.metricInclusion P g ρ f := by
    rw [← C.metricSobolevEquiv_inclusion P g ρ f,ContinuousLinearEquiv.symm_apply_apply]
  unfold metricRealization
  rw [C.hilbertAdjoint_criterion P Q _ hm he]
  · simp only [h]
  · simp only [h,metricInclusion_inner]
    exact hs

theorem metricSmooth_decomposition (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0)
    (hr : C.SobolevSmoothRegularity P Q)
    (hs : (C.metricRealization P g ρ Q).adjoint = C.metricRealization P g ρ Q) :
    IsClosed (Q.map.range : Set C.compatible) ∧ IsCompl Q.map.ker Q.map.range ∧
      ∀ u ∈ Q.map.ker, ∀ v ∈ Q.map.range, C.sobolevMetricInner P g ρ u v = 0 := by
  obtain ⟨hc,hc',ho⟩ := C.hilbertSmooth_decomposition P Q
    (C.metricSobolevEquiv P g ρ).symm hm he hr hs
  refine ⟨hc,hc',?_⟩
  intro u hu v hv
  have h := ho u hu v hv
  rw [← C.metricSobolevEquiv_inclusion P g ρ u,← C.metricSobolevEquiv_inclusion P g ρ v,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    metricInclusion_inner] at h
  exact h

end ANNS.SmoothBundle.CoordinateCover
