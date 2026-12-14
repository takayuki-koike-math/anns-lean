module

public import ANNS.ChapterI.NativeIdentityGlobalPeriod
public import ANNS.ChapterI.NativeIdentityCanonicalAtlas

/-! # I.8.54: general-manifold de Rham theorem for the actual period map

The source is the original chart-defined scalar form complex. The target
is the actual ordinary singular cohomology of mathlib's integer chains.
The map is characterized by the actual integral on smooth simplices.
No triangulation, good cover, smoothing theorem, primitive, or comparison
isomorphism is supplied as an additional input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem periodCohomology_bijective (q : ℕ) : Function.Bijective (periodCohomology A q) :=
  NativeIdentityFlat.originalScalarPeriod_bijective (NativeIdentityCanonical.cocycle M 1)
    (NativeIdentityCanonical.flat M 1) (NativeIdentityCanonical.atlas M 1 E)
    (NativeIdentityCanonical.transitions M 1) A q

theorem ordinaryPeriodCohomology_bijective (q : ℕ) :
    Function.Bijective (ordinaryPeriodCohomology A q) :=
  (ordinaryPeriod_bijective_iff A q).mpr (periodCohomology_bijective A q)

def deRhamSmoothPeriodEquiv (q : ℕ) : ManifoldDeRham.Cohomology A q ≃ₗ[ℂ]
    SimplicialCochains.Cohomology (simplicial E M) ℂ q :=
  LinearEquiv.ofBijective (periodCohomology A q) (periodCohomology_bijective A q)

def deRhamOrdinaryPeriodEquiv (q : ℕ) : ManifoldDeRham.Cohomology A q ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ q :=
  LinearEquiv.ofBijective (ordinaryPeriodCohomology A q) (ordinaryPeriodCohomology_bijective A q)

theorem deRhamOrdinaryPeriodEquiv_apply (q : ℕ) (x : ManifoldDeRham.Cohomology A q) :
    deRhamOrdinaryPeriodEquiv A q x=ordinaryPeriodCohomology A q x := rfl

theorem deRhamOrdinaryPeriodEquiv_restriction (q : ℕ) (x : ManifoldDeRham.Cohomology A q) :
    ordinarySmoothEquiv E M q (deRhamOrdinaryPeriodEquiv A q x)=periodCohomology A q x :=
  ordinaryPeriod_restriction A q x

end ANNS.SmoothSingular
