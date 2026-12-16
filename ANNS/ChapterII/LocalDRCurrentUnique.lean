module

public import ANNS.ChapterII.LocalDRIntegrationSupport

/-! # ANNS II.3.65, II.3.73. Uniqueness and faithfulness on compactly supported forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

namespace Supported
open BundleConnection.Primal MeasureTheory

theorem integrate_injective (q : ℕ) : Function.Injective (integrate c hc A O K q) := by
  intro α β e
  apply Subtype.ext
  apply (Open.globalEquiv A q).symm.injective
  apply integration_injective c hc A O K ⊤ q
  rw [← restrictMap,← restrictMap,e]

theorem current_injective (q p : ℕ) (h : q+p=n) :
    Function.Injective (current c hc A O K q p h) := by
  intro α β e
  apply integrate_injective c hc A O K q
  exact (DualComplex.toDual A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
    n p q (by omega)).injective e

/-- All smooth dual-valued forms together separate compactly supported forms. -/
theorem integral_ext (q p : ℕ) (h : q+p=n) {α β : Forms.compact A q}
    (e : ∀ η : BundleConnection.Forms A p,
      A.coefficientCover.formIntegral (orderedBasis n q p h) α.val.val
          ((A.formCover (Fin p)).glue η) volume O (support c hc A q α) =
      A.coefficientCover.formIntegral (orderedBasis n q p h) β.val.val
          ((A.formCover (Fin p)).glue η) volume O (support c hc A q β)) :
    α = β := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  apply current_injective c hc A O (CompactExhaustion.choice M) q p h
  apply ContinuousLinearMap.ext
  intro η
  rw [integral,integral,e]

end Supported

end ANNS.ChapterII.LocalDeRham
