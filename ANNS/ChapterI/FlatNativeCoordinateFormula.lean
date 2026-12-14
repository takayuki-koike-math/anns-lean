module

public import ANNS.ChapterI.FlatNativeBaseDomains
public import ANNS.ChapterI.NativePrimalForms

/-! # Coordinate evaluation in an arbitrary native flat bundle

The formulas use the underlying standard chart function. They do not compare
large bundle/chart structures by reducing their proof-bearing records.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
open Set Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {p : ℕ}

theorem nativePrimal_coordinate_apply_of_base
    (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) (y : E)
    (hy : (chartAt E (A.point j)).symm y ∈ c.U (c.cover (A.point j)).choose)
    (v : Fin p → E) :
    Primal.coordinate A η j y v=
      c.transition (c.cover (A.point j)).choose (c.cover ((chartAt E (A.point j)).symm y)).choose
        ((chartAt E (A.point j)).symm y) •
      (show Fin r → ℂ from η ((chartAt E (A.point j)).symm y)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (A.point j)).symm y ∘ v)) := by
  change (((c.flatVectorCore hc).localTriv (c.cover (A.point j)).choose).continuousLinearMapAt ℂ
    ((chartAt E (A.point j)).symm y)) _=_
  rw [(c.flatVectorCore hc).localTriv_continuousLinearMapAt hy]
  rfl

theorem nativeDual_coordinate_apply_of_base
    (η : Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (j : A.Index) (y : E)
    (hy : (chartAt E (A.point j)).symm y ∈ c.U (c.cover (A.point j)).choose)
    (v : Fin p → E) (z : Fin r → ℂ) :
    coordinate A η j y v z=
      η ((chartAt E (A.point j)).symm y)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (A.point j)).symm y ∘ v)
        (c.transition (c.cover ((chartAt E (A.point j)).symm y)).choose
          (c.cover (A.point j)).choose ((chartAt E (A.point j)).symm y) • z) := by
  change η ((chartAt E (A.point j)).symm y)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E (A.point j)).symm y ∘ v)
    ((((c.flatVectorCore hc).localTriv (c.cover (A.point j)).choose).symmL ℂ
      ((chartAt E (A.point j)).symm y)) z)=_
  rw [(c.flatVectorCore hc).localTriv_symmL hy]
  rfl

end ANNS.CousinData.Cocycle
