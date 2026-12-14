module

public import ANNS.ChapterI.ManifoldLocallyConstantCohomology
public import ANNS.ChapterI.SingularZeroComponents
public import ANNS.ChapterI.LocallyConstantPathComponents

/-! # I.8.54 in degree zero for every smooth manifold

No connectedness, global chart, triangulation, or good-cover hypothesis is
needed. The actual de Rham quotient and the actual ordinary continuous
singular quotient are complex-linearly isomorphic through locally constant
functions and mathlib's path-component calculation of singular H_0.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.AlgebraicTopology

def singularLocallyConstantEquiv (X : Type*) [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (F : Type*) [AddCommGroup F] [Module ℂ F] :
    SingularCohomology X F 0 ≃ₗ[ℂ] LocallyConstant X F :=
  (singularZeroComponentsEquiv X F).trans (pathComponentsLocallyConstantEquiv X F)

end ANNS.AlgebraicTopology

namespace ANNS.ManifoldZeroCohomology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def singularAllComponentsEquiv : ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ 0 := by
  letI := ChartedSpace.locallyPathConnectedSpace E M
  exact (locallyConstantCohomologyEquiv A).trans (AlgebraicTopology.singularLocallyConstantEquiv M ℂ).symm

theorem singularAllComponentsEquiv_normalization (f : ManifoldDeRham.cycles A 0) (x : M) :
    letI := ChartedSpace.locallyPathConnectedSpace E M
    AlgebraicTopology.singularLocallyConstantEquiv M ℂ
      (singularAllComponentsEquiv A (ManifoldDeRham.classOf A 0 f)) x=value A f.val x := by
  let _ := ChartedSpace.locallyPathConnectedSpace E M
  change ((AlgebraicTopology.singularLocallyConstantEquiv M ℂ)
    ((AlgebraicTopology.singularLocallyConstantEquiv M ℂ).symm
      (locallyConstantCohomologyEquiv A (ManifoldDeRham.classOf A 0 f)))) x=_
  rw [LinearEquiv.apply_symm_apply]
  rfl

end ANNS.ManifoldZeroCohomology
