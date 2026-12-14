module

public import ANNS.ChapterI.RiemannianChartDensity
public import ANNS.ChapterI.AdaptedTangentCoordinates

/-! # Genuine tangent-coordinate densities for the metric Sobolev comparison

The frames are the derivatives of the actual inverse manifold charts. The
norm on each tangent fiber is induced by its Riemannian metric, with its
original topology retained; no Euclidean norm is imposed on native fibers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle
open scoped ContDiff Manifold Bundle Classical

namespace ANNS.SmoothBundle.AdaptedCenters

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (A : AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)

def bundleCoordinateCover : CoordinateCover (E := Fin n → ℝ) (r := r) B where
  Index := A.Index
  countable := A.countable
  chart := A.chart
  chart_smooth := A.modelCover.chart_smooth
  trivialization := A.modelCover.trivialization
  trivialization_mem := A.modelCover.trivialization_mem
  source_subset := A.modelCover.source_subset
  covers := A.modelCover.covers
  compact := A.modelCover.compact
  compact_locally := A.modelCover.compact_locally

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

omit [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
  [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem tangentChart_source (j : A.Index) :
    (A.chart j).source ⊆
      (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ,Fin n → ℝ)) (A.point j)).baseSet := by
  intro x hx
  have h := ((A.chart_source j) ▸ hx).1
  simpa only [TangentBundle.trivializationAt_baseSet] using h

def tangentChartDensity : A.bundleCoordinateCover.PositiveChartDensity :=
  A.bundleCoordinateCover.riemannianChartDensity
    (fun j ↦ trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ,Fin n → ℝ)) (A.point j))
    (A.tangentChart_source)

omit [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
  [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem tangentFrame_coordinate (j : A.Index) {y : Fin n → ℝ} (hy : y ∈ (A.chart j).target)
    (a : Fin n) :
    RiemannianDensity.frame
      (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ,Fin n → ℝ)) (A.point j)) ((A.chart j).symm y) a=
      ChartTangentMaps.inverseTangent (A.chart j) y (Pi.basisFun ℝ (Fin n) a) := by
  rw [A.inverseTangent_eq_symmL j hy]
  rfl

omit [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem tangentChartDensity_formula (j : A.Index) {y : Fin n → ℝ} (hy : y ∈ (A.chart j).target) :
    A.tangentChartDensity.density j y=
      Real.sqrt (Matrix.gram ℝ
        (fun a ↦ ChartTangentMaps.inverseTangent (A.chart j) y (Pi.basisFun ℝ (Fin n) a))).det := by
  change Real.sqrt (RiemannianDensity.gramMatrix _ ((A.chart j).symm y)).det=_
  unfold RiemannianDensity.gramMatrix
  rw [show RiemannianDensity.frame
      (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ,Fin n → ℝ)) (A.point j)) ((A.chart j).symm y)=
      (fun a ↦ ChartTangentMaps.inverseTangent (A.chart j) y (Pi.basisFun ℝ (Fin n) a)) from
    funext (A.tangentFrame_coordinate j hy)]

end ANNS.SmoothBundle.AdaptedCenters
