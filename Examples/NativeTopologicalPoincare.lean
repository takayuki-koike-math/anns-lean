module

import ANNS.ChapterI.NativePrimalPoincareTopology

/-! The actual integral is a continuous linear isomorphism of the original
C-infinity primal quotient and the strong dual of the compact-support LF
quotient. The triangulation is geometric data; no finiteness, Hausdorffness
or pairing isomorphism is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle ANNS
open scoped ContDiff Manifold

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (T : SimplicialStars.Triangulation M κ)

include T in
example (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (p q : ℕ) (h : p+q=n) :
    Nonempty (c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q)) :=
  ⟨NativeFixedIntegration.compactPrimalPoincareContinuousEquivTriangulation c hc A O K T p q h⟩

include T in
example (p : ℕ) : FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) :=
  NativeFixedIntegration.primalFrechet_finite_triangulation c hc A T p

include T in
example (p : ℕ) : T2Space (c.primalFrechetDeRham hc A p) :=
  NativeFixedIntegration.primalFrechet_t2_triangulation c hc A T p
