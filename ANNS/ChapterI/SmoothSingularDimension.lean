module

public import ANNS.ChapterI.SmoothSingularDeRhamComparison
public import ANNS.ChapterI.FormDegreeBounds

/-! # Ordinary complex singular cohomology vanishes above manifold dimension

This uses the proved actual de Rham isomorphism and the pointwise
alternating-map dimension bound. No triangulation or CW dimension
bound is supplied.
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
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem deRham_above_dimension (q : ℕ) (hq : Module.finrank ℝ E<q) :
    Subsingleton (ManifoldDeRham.Cohomology A q) := by
  let : Subsingleton (ManifoldDeRham.Space A q) := FormDegreeBounds.bundleForms_subsingleton A q hq
  let : Subsingleton (ManifoldDeRham.cycles A q) := ⟨fun f g ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  unfold ManifoldDeRham.Cohomology
  infer_instance

variable [T2Space M] [SigmaCompactSpace M]

include A in
theorem ordinaryCohomology_above_dimension (q : ℕ) (hq : Module.finrank ℝ E<q) :
    Subsingleton (AlgebraicTopology.SingularCohomology M ℂ q) := by
  let : Subsingleton (ManifoldDeRham.Cohomology A q) := deRham_above_dimension A q hq
  exact (deRhamOrdinaryPeriodEquiv A q).symm.injective.subsingleton

end ANNS.SmoothSingular
