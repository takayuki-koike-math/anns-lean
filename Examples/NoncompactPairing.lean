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

example (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (U : Opens M) (p q : ℕ) (h : p+q=n) :
    Function.Bijective (openPoincarePairing c hc A O K U p q h) :=
  openPoincarePairing_bijective c hc A O K U p q h

example (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (p q : ℕ) (h : p+q=n) : T2Space (c.nativeCompactSupportDeRham hc A q) :=
  compactSupport_t2 c hc A O K p q h

example (U W : Opens M) (h : U ≤ W) (L : Set M) (hL : IsCompact L)
    (hU : (U : Set M) ⊆ L) (hW : L ⊆ W) (p : ℕ) :
    NativeOpenFlat.FiniteRestriction c hc A p U W h :=
  finiteRestriction_across_compact c hc A p U W h L hL hU hW
