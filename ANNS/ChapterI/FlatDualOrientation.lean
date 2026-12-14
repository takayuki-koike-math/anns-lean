module

public import ANNS.ChapterI.FlatDualAdaptedCover
public import ANNS.ChapterI.OrientedCoverReindex

/-! # The same manifold orientation for the contragredient flat bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem dualOrientedCover (O : OrientedAtlasIntegral.OrientedCover A.chart) :
    OrientedAtlasIntegral.OrientedCover (c.dualAdaptedCenters hc A).chart :=
  O.reindex (c.dualIndexEquiv hc A) (c.dualAdaptedCenters_chart hc A)

end ANNS.CousinData.Cocycle
