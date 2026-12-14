module

import ANNS.ChapterI.SmoothSingularPeriodConsequences
import ANNS.ChapterI.SmoothSingularDimension

/-! Exactness, actual smooth representatives, and the dimension bound. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Bundle ANNS
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

example (p : ℕ) (α : ManifoldDeRham.cycles A (p+1)) :
    SmoothSingular.ordinaryPeriodCohomology A (p+1) (ManifoldDeRham.classOf A (p+1) α)=0 ↔
      ∃ β : ManifoldDeRham.Space A p,ManifoldDeRham.d A p β=α.val :=
  ManifoldDeRham.ordinaryPeriod_zero_iff_exact A p α

example (p : ℕ) (x : AlgebraicTopology.SingularCohomology M ℂ p) :
    ∃ α : ManifoldDeRham.cycles A p,
      SmoothSingular.ordinaryPeriodCohomology A p (ManifoldDeRham.classOf A p α)=x :=
  ManifoldDeRham.ordinary_closed_representative A p x

example (p : ℕ) (hp : Module.finrank ℝ E<p) :
    Subsingleton (AlgebraicTopology.SingularCohomology M ℂ p) :=
  SmoothSingular.ordinaryCohomology_above_dimension A p hp
