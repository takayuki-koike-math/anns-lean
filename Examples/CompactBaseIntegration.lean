module

import ANNS.ChapterI.NativeFiniteCoreComparison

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

variable [CompactSpace M]

example (p : ℕ) : FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) :=
  frechet_finite_of_core c hc A (core_compact c hc A) p

example (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (p q : ℕ) (h : p+q=n) :
    Nonempty (c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q)) :=
  ⟨poincareCompact c hc A O K p q h⟩

example (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (p q : ℕ) (h : p+q=n) :
    Nonempty (c.nativeCompactSupportDeRham hc A q ≃ₗ[ℂ] DualSupportedCurrent c hc A q) :=
  ⟨supportedIntegrationCompact c hc A O K p q h⟩
