import ANNS.ChapterI.SmoothBundleExact

open ANNS.OrthogonalSplitting Bundle Function
open scoped ContDiff Manifold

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
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]
    [IsManifold 𝓘(ℝ,H) ∞ X]
    [FiniteDimensional ℝ H] [T2Space X] [SigmaCompactSpace X]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

example {b : (x : X) → V x →L[ℝ] W x} (hs : SmoothHom H F G b) (hb : ∀ x, Surjective (b x)) :
    ∃ S : (x : X) → W x →L[ℝ] V x, SmoothHom H G F S ∧
      ∀ x,(b x).comp (S x)=ContinuousLinearMap.id ℝ (W x) := split_surjection hs hb

example : Nonempty (ContMDiffRiemannianMetric 𝓘(ℝ,H) ∞ F V) := metric_exists
