module

import ANNS.ChapterI.NativeIntegrationArbitraryCover

/-! # Intrinsic integration on a possibly infinite smooth-cube cover

The geometric intersections are supplied; all comparison theorems are
proved. The fiber transitions need not be trivial. No finiteness of the
cover, current gluing, or comparison map is an assumed analytic input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold
open ANNS NativeFixedIntegration NativeCechForms

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    {κ : Type*} (U : κ → Opens M)
    (hgood : ∀ p (t : Fin (p+1) → κ),intersection U t=⊥ ∨
      HasDiffeomorphicCubeChart c hc A (intersection U t))
    (hcover : ambient U=⊤)

example : ComparisonOn c hc A O K (ambient U) :=
  comparisonOn_arbitrary_diffeomorphic_cover c hc A O K U hgood

example (p q : ℕ) (h : p+q=n) : Bijective (globalCohomologyMap c hc A O K p q h) :=
  globalCohomologyMap_arbitrary_diffeomorphic_cover c hc A O K U hgood hcover p q h

example (p q : ℕ) (h : p+q=n)
    (T : FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q) :
    ∃! a,globalCohomologyMap c hc A O K p q h a=T := by
  have H := globalCohomologyMap_arbitrary_diffeomorphic_cover c hc A O K U hgood hcover p q h
  obtain ⟨a,ha⟩ := H.2 T
  exact ⟨a,ha,fun b hb ↦ H.1 (hb.trans ha.symm)⟩
