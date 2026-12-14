module

import ANNS.ChapterI.NativeIdentityCurrentSingular

/-! I.8.55 and its compatibility with the actual integration map. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Bundle TopologicalSpace ANNS
open scoped ContDiff Manifold

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

example (p q : ℕ) (h : p+q=n) :
    FlatBundleCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q ≃ₗ[ℂ]
      AlgebraicTopology.SingularCohomology M ℂ p :=
  NativeIdentityFlat.currentOrdinaryEquiv c hc A ht O K D p q h

example (p q : ℕ) (h : p+q=n) (x : FlatPrimalDeRham.Cohomology c hc A p) :
    NativeIdentityFlat.currentOrdinaryEquiv c hc A ht O K D p q h
      (NativeFixedIntegration.globalCohomologyMap c hc A O K p q h x)=
      SmoothSingular.ordinaryPeriodCohomology D p (NativeIdentityFlat.scalarCohomologyEquiv c hc A ht D p x) :=
  NativeIdentityFlat.currentOrdinaryEquiv_integration c hc A ht O K D p q h x

example (p : ℕ) :
    FlatBundleCurrents.GeometricCohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K n p ≃ₗ[ℂ] AlgebraicTopology.SingularCohomology M ℂ p :=
  NativeIdentityFlat.geometricCurrentOrdinaryEquiv c hc A ht O K D p
