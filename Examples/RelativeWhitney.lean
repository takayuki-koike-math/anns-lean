import ANNS.ChapterI.WhitneyManifold
import ANNS.ChapterI.SmoothHomotopyGeneral

open ANNS.RelativeSmoothing Set
open scoped ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]


variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace A Z] [IsManifold 𝓘(ℝ,A) ∞ Z]

example {f : M → N} {i : Z → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ i) (hs : IsClosed (range i))
    (hf : Continuous f) (hr : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ (f ∘ i)) :
    ∃ g : M → N,∃ hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g, EqOn g f (range i) ∧
      Nonempty (ContinuousMap.HomotopyRel ⟨f,hf⟩ ⟨g,hg.continuous⟩ (range i)) :=
  whitney hi hs hf hr

example {f g : C(M,N)} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (H : ContinuousMap.Homotopy f g) :
    ∃ K : ℝ × M → N, ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞ K ∧
      (∀ x,K (0,x)=f x) ∧ (∀ x,K (1,x)=g x) := by
  obtain ⟨K,hK,h₀,h₁,_⟩ := smooth_homotopy hf hg H
  exact ⟨K,hK,h₀,h₁⟩
