module

public import ANNS.ChapterII.LocalDRCompactIntegration
public import ANNS.ChapterII.LocalDRPairingSupport

/-! # ANNS II.3.65, II.3.73. Evaluate compactly supported integration on arbitrary smooth dual-valued forms. -/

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

def current (q p : ℕ) (h : q+p=n) (α : Forms.compact A q) :
    StrongDual ℂ (BundleConnection.Forms A p) :=
  DualComplex.toDual A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n p q
    (by omega) (integrate c hc A O K q α)

theorem current_test (q p : ℕ) (h : q+p=n) (α : Forms.compact A q)
    (f : (A.formCover (Fin p)).OpenTestSpace ⊤) :
    current c hc A O K q p h α f.val =
      NativeRegularCurrent.regularLM A (orderedBasis n q p h) volume O K α.val
        ((A.formCover (Fin p)).openTopEquiv K f) := by
  have e := DualComplex.restrictMap_object A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n p q (by omega) (integrate c hc A O K q α)
  rw [restrictMap,geometricIntegration_object c hc A O K ⊤ q p h] at e
  change NativeRegularCurrent.openCurrent A (orderedBasis n q p h) volume O K ⊤
    ((Open.globalEquiv A q).symm α.val) = _ at e
  rw [NativeRegularCurrent.openCurrent_top,LinearEquiv.apply_symm_apply] at e
  exact DFunLike.congr_fun e.symm f

theorem current_apply (q p : ℕ) (h : q+p=n) (α : Forms.compact A q)
    (S : Compacts M) (hs : ∀ x ∉ S, α.val.val x = 0) (η : BundleConnection.Forms A p) :
    current c hc A O K q p h α η =
      A.coefficientCover.formIntegral (orderedBasis n q p h) α.val.val
        ((A.formCover (Fin p)).glue η) volume O S :=
  SupportedPairing.evaluate A (orderedBasis n q p h) volume O α.val S hs K _
    (current_test c hc A O K q p h α) η

def support (q : ℕ) (α : Forms.compact A q) : Compacts M :=
  ⟨closure {x | α.val.val x ≠ 0},(Forms.mem_compact A q α.val).mp α.property⟩

theorem integral (q p : ℕ) (h : q+p=n) (α : Forms.compact A q)
    (η : BundleConnection.Forms A p) :
    current c hc A O K q p h α η =
      A.coefficientCover.formIntegral (orderedBasis n q p h) α.val.val
        ((A.formCover (Fin p)).glue η) volume O (support c hc A q α) :=
  current_apply c hc A O K q p h α _
    (fun _ hx ↦ not_not.mp (fun hz ↦ hx (subset_closure hz))) η

end Supported

end ANNS.ChapterII.LocalDeRham
