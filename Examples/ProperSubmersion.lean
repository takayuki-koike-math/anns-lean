import ANNS.ChapterI.EhresmannFibration

open ANNS.Ehresmann ANNS.SmoothSlices Function TopologicalSpace
open scoped ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
variable {f : M → N}


variable [T2Space M] [SigmaCompactSpace M] [T2Space N]

example (hp : IsProperMap f) (hs : Surjective f) (hf : ContMDiff J L ∞ f)
    (hr : ∀ x,Surjective (mfderiv J L f x)) (q : N) :
    ∃ (_ : ChartedSpace (FiberModel E F) ↥(f ⁻¹' {q})),
      IsManifold 𝓘(ℝ,FiberModel E F) ∞ ↥(f ⁻¹' {q}) ∧
      ∃ V : Opens N, q ∈ V ∧
        ∃ Φ : Diffeomorph J (ModelWithCorners.prod L 𝓘(ℝ,FiberModel E F))
            ↥(domain hp V) (↥V × ↥(f ⁻¹' {q})) ∞, ∀ x,(Φ x).1.val=f x.val := by
  obtain ⟨a,b,_,V,hV,e,h⟩ := trivialization hp hs hf hr q
  exact ⟨a,b,V,hV,e,h⟩
