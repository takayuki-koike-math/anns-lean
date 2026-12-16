module

public import ANNS.ChapterII.LocalDRIntegrationSupport

/-! # ANNS II.3.65, II.3.73. Compactly supported integration is independent of the exhaustion in every degree. -/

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

variable (L : CompactExhaustion M)

theorem current_independent (q p : ℕ) (h : q+p=n) (α : Forms.compact A q) :
    current c hc A O K q p h α = current c hc A O L q p h α := by
  apply ContinuousLinearMap.ext
  intro η
  rw [integral,integral]

theorem integrate_independent (q : ℕ) (α : Forms.compact A q) :
    integrate c hc A O K q α = integrate c hc A O L q α := by
  by_cases hq : q ≤ n
  · apply (DualComplex.toDual A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      n (n-q) q (by omega)).injective
    exact current_independent c hc A O K L q (n-q) (by omega) α
  · exact (DualComplex.above A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n q (by omega)).elim _ _

theorem integrateCycle_independent (q : ℕ) (z : cycles c hc A q) :
    integrateCycle c hc A O K q z = integrateCycle c hc A O L q z :=
  Subtype.ext (integrate_independent c hc A O K L q _)

end Supported

end ANNS.ChapterII.LocalDeRham
