module

public import ANNS.ChapterI.SmoothMetricExistence
public import ANNS.ChapterI.SmoothOrthogonalSplitting
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # I.8.5. Splitting over arbitrary smooth manifolds and existence of a tangent metric -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.OrthogonalSplitting

open Bundle
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : X → Type*} [∀ x,AddCommGroup (W x)] [∀ x,TopologicalSpace (W x)]
    [∀ x,Module ℝ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℝ G W]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H X] [IsManifold 𝓘(ℝ,H) ∞ X] [FiniteDimensional ℝ H]
    [T2Space X] [SigmaCompactSpace X]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- A short exact sequence splits. The surjective arrow alone suffices. -/
theorem split_surjection {b : (x : X) → V x →L[ℝ] W x}
    (hs : SmoothHom H F G b) (hb : ∀ x,Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℝ] V x, SmoothHom H G F S ∧
      ∀ x,(b x).comp (S x)=ContinuousLinearMap.id ℝ (W x) := by
  obtain ⟨g⟩ := metric_exists (H:=H) (F:=F) (V:=V)
  obtain ⟨S,hS,h⟩ := splitting_with_metric g hs hb
  exact ⟨S,hS,fun x ↦ ContinuousLinearMap.ext fun v ↦ (h x v).1⟩

theorem tangent_metric_exists :
    Nonempty (ContMDiffRiemannianMetric 𝓘(ℝ,H) ∞ H (fun x : X ↦ TangentSpace 𝓘(ℝ,H) x)) :=
  metric_exists (H:=H) (F:=H) (V:=fun x : X ↦ TangentSpace 𝓘(ℝ,H) x)

end ANNS.OrthogonalSplitting
