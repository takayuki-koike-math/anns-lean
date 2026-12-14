module

import ANNS.ChapterI.FlatPrimalPeriods

/-! Actual periods for arbitrary flat bundles on a simply-connected manifold. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle ANNS
open scoped ContDiff Manifold

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] [SimplyConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

example (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M (Fin r → ℂ) p := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  exact FlatPrimalPeriods.ordinaryPeriodEquiv c hc A D p

example (p : ℕ) :
    let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
    Function.Bijective (FlatPrimalPeriods.ordinaryCohomology c hc A D p) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  exact FlatPrimalPeriods.ordinaryCohomology_bijective c hc A D p
