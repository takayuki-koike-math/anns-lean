module

import ANNS.ChapterI.ManifoldContinuousHomotopy

/-! I.8.42 for smooth endpoint maps and an arbitrary continuous homotopy. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Bundle ANNS
open scoped ContDiff Manifold

universe u v w
variable {E : Type v} {V : Type w} {M N : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (f g : N → M) (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f) (hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ g)

example (H : ContinuousMap.Homotopy (⟨f,hf.continuous⟩ : C(N,M)) ⟨g,hg.continuous⟩)
    (p : ℕ) (x : ManifoldDeRham.Cohomology A p) :
    ManifoldDeRham.pullback A D f hf p x=ManifoldDeRham.pullback A D g hg p x :=
  ManifoldDeRham.pullback_continuousHomotopy A D f g hf hg H p x

example (H : ContinuousMap.Homotopic (⟨f,hf.continuous⟩ : C(N,M)) ⟨g,hg.continuous⟩) (p : ℕ) :
    ManifoldDeRham.pullback A D f hf p=ManifoldDeRham.pullback A D g hg p :=
  ManifoldDeRham.pullback_continuouslyHomotopic A D f g hf hg H p
