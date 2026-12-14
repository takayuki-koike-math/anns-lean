module

public import ANNS.ChapterI.SmoothGramVolume
public import ANNS.ChapterI.TangentRiemannianDensity
public import ANNS.ChapterI.EllipticMetricBlocks
public import ANNS.ChapterI.RiemannianChartJacobian

/-! # The smooth volume factor of the tangent Riemannian metric on adapted charts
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

namespace ANNS.SmoothBundle.AdaptedCenters

open scoped Bundle Classical
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (A : AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

omit [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem tangentDensity_smooth :
    A.bundleCoordinateCover.SmoothDensity A.tangentChartDensity := by
  intro j
  exact RiemannianDensity.smooth_density
    (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ,Fin n → ℝ)) (A.point j))
    (A.chart j) (A.bundleCoordinateCover.chart_smooth j) (A.tangentChart_source j)

end ANNS.SmoothBundle.AdaptedCenters
