import ANNS.ChapterI.TubularNeighborhood

open ANNS.NormalTube TopologicalSpace
open scoped ContDiff Manifold

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

    [T2Space M] [SigmaCompactSpace M] {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
include hi

example (d : Y) : ∃ (U : Opens M) (r : M → Y), (∀ y,i y ∈ U) ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ r U ∧ Function.LeftInverse r i := smooth_retraction hi d

example : ∃ (g : ANNS.NormalGeometry.NativeMetric E M) (N : Neighborhood g F i),
    letI := N.atlasModel.chartedSpace
    ∃ D : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ↥N.tube ↥N.imageTube ∞,
      ∀ y,(D ⟨zeroSection g F i y,N.contains y⟩).val=i y := by
  obtain ⟨g,N,_,_,D,_,hd⟩ := tubular_neighborhood hi
  exact ⟨g,N,D,hd⟩
