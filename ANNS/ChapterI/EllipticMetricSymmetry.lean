module

public import ANNS.ChapterI.EllipticFormalAdjoint
public import ANNS.ChapterI.EllipticMetricBlocks

/-! # ANNS I.8.35 for positive chart densities with smooth Hermitian matrix coefficients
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
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

    {m : ℕ} (Q : C.DifferentialOperator m)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [CompactSpace M]

theorem elliptic_metric_selfAdjoint (hm : 0 < m) (h : C.IsElliptic Q)
    (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ)
    (hs : ∀ f t, C.sobolevMetricInner P g ρ (Q.map f) t = C.sobolevMetricInner P g ρ f (Q.map t)) :
    (C.metricRealization P g ρ Q).adjoint = C.metricRealization P g ρ Q := by
  apply C.elliptic_hilbert_selfAdjoint P Q _ hm h
    (C.hasFrameFormula_of_gram P _ (C.metric_gram_formula P g ρ hg hρ))
  intro f t
  rw [C.metric_pairing_smooth,C.metric_pairing_smooth,hs]

theorem elliptic_metric_decomposition (hm : 0 < m) (h : C.IsElliptic Q)
    (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ)
    (hs : ∀ f t, C.sobolevMetricInner P g ρ (Q.map f) t = C.sobolevMetricInner P g ρ f (Q.map t)) :
    IsClosed (Q.map.range : Set C.compatible) ∧ IsCompl Q.map.ker Q.map.range ∧
      ∀ u ∈ Q.map.ker, ∀ v ∈ Q.map.range, C.sobolevMetricInner P g ρ u v = 0 :=
  C.metricSmooth_decomposition P g ρ Q hm (C.elliptic_smoothEstimate P Q hm h 0)
    (C.elliptic_smoothRegularity P Q hm h)
    (C.elliptic_metric_selfAdjoint P g ρ Q hm h hg hρ hs)

end ANNS.SmoothBundle.CoordinateCover
