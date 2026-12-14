module

public import ANNS.ChapterI.RiemannianChartJacobian

/-! The metric comparison can use genuine tangent-coordinate volume densities. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
open ANNS Set Function Topology Bundle
open scoped ContDiff Manifold Bundle Classical

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (A.bundleCoordinateCover.chart j).source))
    (h : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)

example : A.bundleCoordinateCover.MetricL2Space P h A.tangentChartDensity ≃L[ℂ]
    A.bundleCoordinateCover.SobolevSpace P 0 :=
  A.bundleCoordinateCover.metricSobolevEquiv P h A.tangentChartDensity

example (j : A.Index) {y : Fin n → ℝ} (hy : y ∈ (A.chart j).target) :
    A.tangentChartDensity.density j y=
      Real.sqrt (Matrix.gram ℝ
        (fun a ↦ ChartTangentMaps.inverseTangent (A.chart j) y (Pi.basisFun ℝ (Fin n) a))).det :=
  A.tangentChartDensity_formula j hy

example (c d : OpenPartialHomeomorph M (Fin n → ℝ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    {y : Fin n → ℝ} (hy : y ∈ (c.symm.trans d).source) :
    RiemannianDensity.coordinateDensity c y=
      |(RiemannianDensity.coordinateMatrix (fderiv ℝ (c.symm.trans d) y)).det| *
        RiemannianDensity.coordinateDensity d (c.symm.trans d y) :=
  RiemannianDensity.coordinateDensity_transition c d hc hd hy
