module

import ANNS.ChapterI.SmoothSingularDeRhamComparison

/-! The actual I.8.54 period map on arbitrary finite-dimensional smooth manifolds. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Bundle ANNS
open scoped ContDiff Manifold

universe u v
variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

example (q : ℕ) : Function.Bijective (SmoothSingular.ordinaryPeriodCohomology A q) :=
  SmoothSingular.ordinaryPeriodCohomology_bijective A q

example (q : ℕ) : ManifoldDeRham.Cohomology A q ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ q :=
  SmoothSingular.deRhamOrdinaryPeriodEquiv A q

example (q : ℕ) (x : ManifoldDeRham.Cohomology A q) :
    SmoothSingular.ordinarySmoothEquiv E M q (SmoothSingular.deRhamOrdinaryPeriodEquiv A q x)=
      SmoothSingular.periodCohomology A q x :=
  SmoothSingular.deRhamOrdinaryPeriodEquiv_restriction A q x

example (q : ℕ) (x y : ManifoldDeRham.Cohomology A q)
    (h : SmoothSingular.ordinaryPeriodCohomology A q x=SmoothSingular.ordinaryPeriodCohomology A q y) : x=y :=
  (SmoothSingular.ordinaryPeriodCohomology_bijective A q).1 h

example (q : ℕ) (y : AlgebraicTopology.SingularCohomology M ℂ q) :
    ∃ x,SmoothSingular.ordinaryPeriodCohomology A q x=y :=
  (SmoothSingular.ordinaryPeriodCohomology_bijective A q).2 y
