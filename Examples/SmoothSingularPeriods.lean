module

import ANNS.ChapterI.IntegerSmoothSingularChains
import ANNS.ChapterI.PuncturedCircle

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
open ANNS Bundle
open scoped ContDiff Manifold

example (z : Circle) : ConnectedSpace ↥({z}ᶜ : Set Circle) :=
  Spheres.circle_complement_connected z

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

example {n : ℕ} (s : SmoothSingular.Chain E M (n+2)) :
    SmoothSingular.boundary (SmoothSingular.boundary s)=0 :=
  SmoothSingular.boundary_square s

example {n : ℕ} (σ τ : ManifoldSimplexCurrents.NearSimplex E M n)
    (h : Set.EqOn σ.map τ.map (SimplexCurrents.simplex n)) :
    ManifoldSimplexCurrents.current A σ=ManifoldSimplexCurrents.current A τ :=
  ManifoldSimplexCurrents.current_eq_of_eqOn A σ τ h
