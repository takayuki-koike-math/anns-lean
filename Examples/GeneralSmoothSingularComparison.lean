module

import ANNS.ChapterI.SmoothSingularOrdinaryPeriods

/-! General manifolds, arbitrary open domains, and the actual ordinary period map. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Bundle
open scoped Manifold ContDiff
open ANNS

universe u v

example (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (W : Opens M) (q : ℕ) :
    Function.Bijective (SimplicialCochains.cohomologyPullback ℂ
      (SmoothSingular.ordinarySubsetMap (E := E) (W : Set M)) q) :=
  SmoothSingular.general_open_ordinary_restriction_bijective E M W q

example (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (q : ℕ) :
    AlgebraicTopology.SingularCohomology M ℂ q ≃ₗ[ℂ]
      SimplicialCochains.Cohomology (SmoothSingular.simplicial E M) ℂ q :=
  SmoothSingular.ordinarySmoothEquiv E M q

example {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (q : ℕ) (x : ManifoldDeRham.Cohomology A q) :
    SmoothSingular.ordinarySmoothEquiv E M q (SmoothSingular.ordinaryPeriodCohomology A q x)=
      SmoothSingular.periodCohomology A q x :=
  SmoothSingular.ordinaryPeriod_restriction A q x
