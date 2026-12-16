module

public import ANNS.ChapterII.LocalDRFormula73

/-! # ANNS II.3.65, II.3.73. Integrate a supported form as an element of the signed continuous-dual complex. -/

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
open BundleConnection.Primal

def integrate (q : ℕ) : Forms.compact A q →ₗ[ℂ] (fullComplex c hc A).X q :=
  (restrictionEquiv c hc A q).symm.toLinearMap.comp
    (((integration c hc A O K).onCompact q).comp (Forms.compactEquiv A q).symm.toLinearMap)

theorem restriction (q : ℕ) (α : Forms.compact A q) :
    restrictionEquiv c hc A q (integrate c hc A O K q α) =
      (integration c hc A O K).onCompact q ((Forms.compactEquiv A q).symm α) :=
  LinearEquiv.apply_symm_apply _ _

theorem restrictMap (q : ℕ) (α : Forms.compact A q) :
    (DualComplex.restrictMap A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n).f q
      (integrate c hc A O K q α) =
    geometricIntegration c hc A O K ⊤ q ((Open.globalEquiv A q).symm α.val) :=
  congrArg Subtype.val (restriction c hc A O K q α)

theorem integrate_d (q : ℕ) (α : Forms.compact A q) :
    integrate c hc A O K (q+1) (compactD c hc A q α) =
      IntegerCochain.d (fullComplex c hc A) q (integrate c hc A O K q α) := by
  apply (restrictionEquiv c hc A (q+1)).injective
  rw [restriction,restrictionEquiv_d,restriction,← Diagram.Morphism.comm_compact]
  rfl

abbrev cycles (q : ℕ) :=
  NonnegativeCohomology.cycles (C := fun i ↦ ↥(Forms.compact A i)) (compactD c hc A) q

def integrateCycle (q : ℕ) (z : cycles c hc A q) :
    NonnegativeCohomology.cycles (IntegerCochain.d (fullComplex c hc A)) q :=
  ⟨integrate c hc A O K q z.val,by
    change IntegerCochain.d _ q _ = 0
    rw [← integrate_d,z.property,map_zero]⟩

end Supported

end ANNS.ChapterII.LocalDeRham
