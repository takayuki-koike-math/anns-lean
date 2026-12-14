module

public import ANNS.ChapterI.SmoothSingularGeneralComparison
public import ANNS.ChapterI.SmoothSingularPeriodCochain

/-! # The actual period map with ordinary singular cohomology as target

The previously constructed integral cochain on smooth simplices determines
a unique ordinary singular cohomology class by the proved actual
restriction isomorphism. Bijectivity of this period map is kept separate
from the already proved smooth/ordinary restriction theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Bundle
open scoped Manifold ContDiff

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def ordinaryPeriodCohomology (q : ℕ) :
    ManifoldDeRham.Cohomology A q →ₗ[ℂ] AlgebraicTopology.SingularCohomology M ℂ q :=
  (ordinarySmoothEquiv E M q).symm.toLinearMap.comp (periodCohomology A q)

theorem ordinaryPeriod_restriction (q : ℕ) (x : ManifoldDeRham.Cohomology A q) :
    ordinarySmoothEquiv E M q (ordinaryPeriodCohomology A q x)=periodCohomology A q x :=
  (ordinarySmoothEquiv E M q).apply_symm_apply _

theorem ordinaryPeriod_unique (q : ℕ) (x : ManifoldDeRham.Cohomology A q)
    (y : AlgebraicTopology.SingularCohomology M ℂ q)
    (hy : ordinarySmoothEquiv E M q y=periodCohomology A q x) :
    y=ordinaryPeriodCohomology A q x := by
  apply (ordinarySmoothEquiv E M q).injective
  rw [ordinaryPeriod_restriction,hy]

theorem ordinaryPeriod_bijective_iff (q : ℕ) :
    Function.Bijective (ordinaryPeriodCohomology A q) ↔ Function.Bijective (periodCohomology A q) := by
  constructor
  · intro h
    have he : (ordinarySmoothEquiv E M q).toLinearMap.comp (ordinaryPeriodCohomology A q)=periodCohomology A q := by
      apply LinearMap.ext
      exact ordinaryPeriod_restriction A q
    rw [← he]
    exact (ordinarySmoothEquiv E M q).bijective.comp h
  · intro h
    exact (ordinarySmoothEquiv E M q).symm.bijective.comp h

end ANNS.SmoothSingular
