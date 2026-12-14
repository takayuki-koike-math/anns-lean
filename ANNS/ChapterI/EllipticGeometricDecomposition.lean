module

public import ANNS.ChapterI.EllipticVolumeIntegral

/-! # ANNS I.8.35 with the canonical volume and smooth Hermitian metric

Formal symmetry and orthogonality are expressed using integrals of actual sections. The unbounded adjoint is computed on the completion for this metric.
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

open scoped Bundle
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)

    {m : ℕ} (Q : C.DifferentialOperator m)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [CompactSpace M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [MeasurableSpace M] [BorelSpace M]

theorem elliptic_geometric_selfAdjoint (hm : 0 < m) (h : C.IsElliptic Q)
    (hg : C.SmoothHermitian g)
    (hs : ∀ s f,(∫ p,C.pointPair g (Q.map s) f p ∂C.riemannianVolume P) =
      ∫ p,C.pointPair g s (Q.map f) p ∂C.riemannianVolume P) :
    (C.metricRealization P g C.canonicalDensity Q).adjoint =
      C.metricRealization P g C.canonicalDensity Q := by
  apply C.elliptic_metric_selfAdjoint P g _ Q hm h hg C.canonicalDensity_smooth
  intro s f
  rw [C.metricInner_riemannian,C.metricInner_riemannian]
  exact hs s f

theorem elliptic_geometric_decomposition (hm : 0 < m) (h : C.IsElliptic Q)
    (hg : C.SmoothHermitian g)
    (hs : ∀ s f,(∫ p,C.pointPair g (Q.map s) f p ∂C.riemannianVolume P) =
      ∫ p,C.pointPair g s (Q.map f) p ∂C.riemannianVolume P) :
    IsClosed (Q.map.range : Set C.compatible) ∧ IsCompl Q.map.ker Q.map.range ∧
      ∀ u ∈ Q.map.ker, ∀ v ∈ Q.map.range,
        (∫ p,C.pointPair g u v p ∂C.riemannianVolume P) = 0 := by
  obtain ⟨hc,hd,ho⟩ := C.metricSmooth_decomposition P g C.canonicalDensity Q hm
    (C.elliptic_smoothEstimate P Q hm h 0) (C.elliptic_smoothRegularity P Q hm h)
    (C.elliptic_geometric_selfAdjoint P g Q hm h hg hs)
  refine ⟨hc,hd,fun u hu v hv ↦ ?_⟩
  exact (C.metricInner_integral P g C.canonicalDensity u v).symm.trans (ho u hu v hv)

end ANNS.SmoothBundle.CoordinateCover
