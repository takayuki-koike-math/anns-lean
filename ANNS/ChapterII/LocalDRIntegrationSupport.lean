module

public import ANNS.ChapterII.LocalDRPreserveSupport
public import ANNS.ChapterII.LocalDREvaluate
public import ANNS.ChapterI.NativeIntegrationLocalComparison

/-! # ANNS II.3.65, II.3.73. On arbitrary opens the integration morphism is injective and preserves the full support. -/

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

theorem integration_injective (U : Opens M) (q : ℕ) :
    Function.Injective (geometricIntegration c hc A O K U q) := by
  intro α β he
  by_cases hq : q ≤ n
  · let p := n-q
    have h : q+p=n := by omega
    apply NativeRegularCurrent.openCurrent_injective A (orderedBasis n q p h) volume O K U
    change NativeFixedIntegration.integration c hc A O K U q p h α =
      NativeFixedIntegration.integration c hc A O K U q p h β
    rw [← geometricIntegration_object,← geometricIntegration_object,he]
  · exact (primalSpace_above c hc A U q (by omega)).elim _ _

theorem support_integration (q : ℕ) (α : Open.Space A ⊤ q) :
    (currentWeights c hc A q).support (geometricIntegration c hc A O K ⊤ q α) =
      closure {x | α.val x ≠ 0} :=
  ((Forms.weights A q).support_injective (currentWeights c hc A q)
    (integrationPresheaf c hc A O K q)
    (fun U ↦ integration_injective c hc A O K U q) α).trans (Forms.support_eq A q α)

theorem support_current (q : ℕ) (α : Forms.compact A q) :
    (currentWeights c hc A q).support
      (restrictionEquiv c hc A q (integrate c hc A O K q α)).val =
    (support c hc A q α : Set M) := by
  rw [restriction]
  exact support_integration c hc A O K q ((Open.globalEquiv A q).symm α.val)

theorem compact_iff (q : ℕ) (α : Open.Space A ⊤ q) :
    geometricIntegration c hc A O K ⊤ q α ∈ (currentWeights c hc A q).compact ↔
    IsCompact (closure {x | α.val x ≠ 0}) := by
  change IsCompact ((currentWeights c hc A q).support _) ↔ _
  rw [support_integration]

end Supported

end ANNS.ChapterII.LocalDeRham
