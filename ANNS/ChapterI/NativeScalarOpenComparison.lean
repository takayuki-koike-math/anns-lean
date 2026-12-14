module

public import ANNS.ChapterI.NativeOpenParallelCohomology
public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.SingularHomeomorphCohomology
public import ANNS.ChapterI.SingularZeroComponents

/-! # I.8.54–56. Scalar comparison on an arbitrary open subspace -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

open scoped ContDiff Manifold
set_option synthInstance.maxHeartbeats 400000
namespace ANNS.Hypersurface

open Bundle NativeIdentityCanonical

variable (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]

abbrev H (U : Opens M) (p : ℕ) :=
  NativeOpenFlat.Cohomology (cocycle M 1) (flat M 1) (atlas M 1 E) U p

def ordinary (U : Opens M) (p : ℕ) :
    H E U p ≃ₗ[ℂ] AlgebraicTopology.SingularCohomology U ℂ p := by
  let B : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)) :=
    (SmoothBundle.nonempty_adaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))).some
  exact (NativeIdentityFlat.openPeriodEquiv (cocycle M 1) (flat M 1) (atlas M 1 E)
    (transitions M 1) B U p).trans ((NativeIdentityFlat.smoothOpenFunctionEquiv (E := E) U p).trans
      (AlgebraicTopology.singularFunctionCohomologyEquiv U ℂ p))

def globalOrdinary (p : ℕ) :
    H E (⊤ : Opens M) p ≃ₗ[ℂ] AlgebraicTopology.SingularCohomology M ℂ p :=
  (ordinary E ⊤ p).trans (AlgebraicTopology.singularHomeomorphEquiv ℂ
    (Homeomorph.Set.univ M) p).symm

end ANNS.Hypersurface
