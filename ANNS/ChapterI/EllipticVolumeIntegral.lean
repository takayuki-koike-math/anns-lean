module

public import ANNS.ChapterI.EllipticCanonicalVolume

/-! # Construction and uniqueness of dV and the metric L² integral on a compact manifold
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
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

open RiemannianDensity
open scoped Bundle
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

def riemannianVolume : Measure M := C.partitionVolume P C.canonicalDensity

instance riemannianVolume_finite : IsFiniteMeasure (C.riemannianVolume P) :=
  C.partitionVolume_finite P _

theorem riemannianVolume_spec : IsRiemannianVolume n (C.riemannianVolume P) :=
  C.partitionVolume_riemannian P _ C.canonicalDensity_riemannian

theorem riemannianVolume_eq {μ : Measure M} (h : IsRiemannianVolume n μ) :
    C.riemannianVolume P = μ :=
  C.riemannianVolume_unique (C.riemannianVolume_spec P) h

variable [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)

theorem metricInner_riemannian (s f : C.compatible) :
    C.sobolevMetricInner P g C.canonicalDensity s f =
      ∫ p,(g.form p).inner (C.glue s p) (C.glue f p) ∂C.riemannianVolume P :=
  C.metricInner_integral P g _ s f

theorem metric_completion_riemannian (s f : C.compatible) :
    inner ℂ (C.metricInclusion P g C.canonicalDensity s) (C.metricInclusion P g C.canonicalDensity f) =
      ∫ p,(g.form p).inner (C.glue s p) (C.glue f p) ∂C.riemannianVolume P := by
  rw [metricInclusion_inner,C.metricInner_riemannian]

end ANNS.SmoothBundle.CoordinateCover
