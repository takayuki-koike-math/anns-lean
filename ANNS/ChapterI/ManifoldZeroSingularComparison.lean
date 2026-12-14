module

public import ANNS.ChapterI.ManifoldZeroCohomology
public import ANNS.ChapterI.SingularCohomologyScalars

/-! # I.8.54 in degree zero on a path-connected general manifold

Both sides use their existing actual quotient definitions. The comparison
is complex linear, sends the de Rham class of a closed zero-form to its
constant value under the singular augmentation, and is independent of the
chosen evaluation point. No global chart or good cover is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldZeroCohomology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [PathConnectedSpace M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def singularEquiv (a : M) : ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ 0 :=
  (cohomologyEquiv A a).trans (AlgebraicTopology.singularCohomologyZeroComplexEquiv M ℂ).symm

theorem singularEquiv_normalization (a : M) (f : ManifoldDeRham.cycles A 0) :
    AlgebraicTopology.singularCohomologyZeroComplexEquiv M ℂ
      (singularEquiv A a (ManifoldDeRham.classOf A 0 f))=value A f.val a :=
  (AlgebraicTopology.singularCohomologyZeroComplexEquiv M ℂ).apply_symm_apply _

theorem singularEquiv_independent (a b : M) (x : ManifoldDeRham.Cohomology A 0) :
    singularEquiv A a x=singularEquiv A b x := by
  obtain ⟨f,rfl⟩ := ManifoldDeRham.classOf_surjective A 0 x
  apply (AlgebraicTopology.singularCohomologyZeroComplexEquiv M ℂ).injective
  rw [singularEquiv_normalization,singularEquiv_normalization]
  exact (closed_locallyConstant A f.val f.property).apply_eq_of_preconnectedSpace a b

end ANNS.ManifoldZeroCohomology
