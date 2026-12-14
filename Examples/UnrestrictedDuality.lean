module

import ANNS.ChapterI.PoincareStrongGeneral
import ANNS.ChapterI.SupportedIntegrationGeneral

/-! I.8.49 and I.8.53 for arbitrary flat coefficients. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle ANNS TopologicalSpace ANNS.NativeFixedIntegration
open scoped ContDiff Manifold

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

variable (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

include O K in
example (p : ℕ) : T2Space (c.primalFrechetDeRham hc A p) :=
  ordinary_hausdorff c hc A O K p

include O K in
example (p q : ℕ) (h : p+q=n) :
    Nonempty (c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q)) ∧
    Nonempty (c.nativeCompactSupportDeRham hc A q ≃ₗ[ℂ] DualSupportedCurrent c hc A q) :=
  ⟨⟨poincareStrongGeneral c hc A O K p q h⟩,⟨supportedIntegrationGeneral c hc A O K p q h⟩⟩

local instance supportAdd : ∀ i, AddCommGroup (BundleConnection.OpenTests A ⊤ i) := fun _ ↦ inferInstance
local instance supportModule : ∀ i, Module ℂ (BundleConnection.OpenTests A ⊤ i) := fun _ ↦ inferInstance

example (p q : ℕ) (h : p+q=n)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    supportedIntegrationGeneral c hc A O K p q h (c.nativeCompactSupportClassOf hc A q η) =
      supportedRegularClass c hc A O K p q h η :=
  supportedIntegrationGeneral_classOf c hc A O K p q h η
