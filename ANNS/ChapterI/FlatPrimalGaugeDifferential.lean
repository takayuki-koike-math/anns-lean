module

public import ANNS.ChapterI.FlatPrimalDifferential
public import ANNS.ChapterI.FlatPrimalDeRham

/-! # The actual native primal connection in its constructed global flat frame

Local constancy of the proved gauge removes the derivative of the frame.
Thus the genuine connection agrees with the exterior derivative of the
actual global coefficient vectors on each adapted chart.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

theorem nativeFlatPrimalCoordinate_local_d (p : ℕ) (f : Primal.Forms A p) (j : A.Index) {y : E}
    (hy : y ∈ (A.chart j).target) :
    c.flatPrimalCoordinate hc (A.chart j) (FlatPrimalDeRham.d c hc A p f).val y=
      extDeriv (c.flatPrimalCoordinate hc (A.chart j) f.val) y := by
  exact c.flatPrimalCoordinate_local_d hc A f j hy

end ANNS.CousinData.Cocycle
