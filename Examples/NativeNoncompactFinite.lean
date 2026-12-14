module

import ANNS.ChapterI.NativePrimalFiniteTopology
import ANNS.ChapterI.NativeCompactDiffeomorphicCube
import ANNS.ChapterI.NativeGeneralPoincarePairing

/-! Noncompact finite-cover consequences in the original form spaces.
There is intentionally no CompactSpace instance in these examples.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open ANNS Bundle TopologicalSpace
open scoped ContDiff Manifold

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (s : Finset κ) (U : κ → Opens M)

example (hgood : ∀ t : Finset κ, t.Nonempty → t ⊆ s →
    t.inf U = ⊥ ∨ ContractibleSpace (t.inf U : Opens M)) (hcover : s.sup U = ⊤)
    (p : ℕ) : T2Space (c.primalFrechetDeRham hc A p) :=
  c.primalFrechet_t2_good_cover hc A s U hgood hcover p

example (hgood : ∀ t : Finset κ, t.Nonempty → t ⊆ s →
    t.inf U = ⊥ ∨ ContractibleSpace (t.inf U : Opens M)) (hcover : s.sup U = ⊤)
    (p : ℕ) : IsClosed ((c.primalFrechetDCLM hc A p).range :
      Set (c.primalFrechetForms hc A (p+1))) :=
  c.primalFrechetD_range_closed_good_cover hc A s U hgood hcover p

example (hgood : ∀ t : Finset κ, t.Nonempty → t ⊆ s →
    t.inf U = ⊥ ∨ NativeFixedIntegration.HasDiffeomorphicCubeChart c hc A (t.inf U))
    (hcover : s.sup U = ⊤) (p : ℕ) :
    FiniteDimensional ℂ (NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) ⊤ p) :=
  NativeOpenCompact.global_finite_diffeomorphic_cover c hc A s U hgood hcover p

example (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (V W : Opens M) (hVW : V ≤ W) (p q : ℕ) (h : p+q=n)
    (x : NativeOpenFlat.Cohomology c hc A W p)
    (y : NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) V q) :
    NativeFixedIntegration.openPoincarePairing c hc A O K V p q h
      (NativeOpenFlat.cohomologyRestriction c hc A V W hVW p x) y=
    NativeFixedIntegration.openPoincarePairing c hc A O K W p q h x
      (NativeOpenCurrents.testCohomologyInclusion A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) V W hVW q y) :=
  NativeFixedIntegration.openPoincarePairing_restriction c hc A O K V W hVW p q h x y
