module

public import ANNS.ChapterI.EllipticPointProduct
public import ANNS.ChapterI.EllipticChartIntegral
public import ANNS.ChapterI.EllipticMetricBlocks

/-! # Compute the Hermitian integral in any one chart containing the support of either section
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
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n μ)

open RiemannianDensity

omit [MeasurableSpace M] [BorelSpace M] in
theorem chart_gram (j : C.Index) (s t : C.compatible) {y : Chart n} (hy : y ∈ (C.chart j).target) :
    gramPair (C.metricBlock g C.canonicalDensity j y)
      (C.coordinateValue s j y) (C.coordinateValue t j y) =
    coordinateDensity (C.chart j) y • C.pointPair g s t ((C.chart j).symm y) := by
  have he (u : C.compatible) :
      (C.trivialization j).symmₗ ℂ ((C.chart j).symm y) (C.coordinateValue u j y) =
        C.glue u ((C.chart j).symm y) := by
    exact (congrArg ((C.trivialization j).symmₗ ℂ ((C.chart j).symm y))
      (C.coordinate_glue u j hy).symm).trans
        ((C.trivialization j).symmₗ_linearMapAt (C.source_subset j ((C.chart j).map_target hy)) _)
  rw [metricBlock,hermitianBlock_pair,he,he,Complex.real_smul]
  rfl

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

include hμ in
theorem paired_chart (j : C.Index) (s t : C.compatible)
    (h : C.TestOn (C.chart j).source s ∨ C.TestOn (C.chart j).source t) :
    C.paired g μ s t =
      ∫ y,gramPair (C.metricBlock g C.canonicalDensity j y)
        (C.coordinateValue s j y) (C.coordinateValue t j y) := by
  have hz (x) (hx : x ∉ (C.chart j).source) : C.pointPair g s t x = 0 :=
    C.pointPair_vanish g (h.imp (fun h ↦ h.zero_outside hx) (fun h ↦ h.zero_outside hx))
  rw [paired,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    hμ.chart_integral (C.chart_smooth j) (C.pointPair_continuous g s t).continuousOn]
  have he (u : C.compatible) (y) (hy : y ∉ (C.chart j).target) : C.coordinateValue u j y = 0 :=
    funext fun a ↦ (u.val j a).property.2 _ hy
  have hzero (y) (hy : y ∉ (C.chart j).target) :
      gramPair (C.metricBlock g C.canonicalDensity j y)
        (C.coordinateValue s j y) (C.coordinateValue t j y) = 0 := by
    rw [he t y hy,gramPair_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact setIntegral_congr_fun (C.chart j).open_target.measurableSet
    (fun _ hy ↦ (C.chart_gram g j s t hy).symm)

end ANNS.SmoothBundle.CoordinateCover
