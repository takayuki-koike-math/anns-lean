module

public import ANNS.ChapterI.NativeTriangulatedNeighborhoods
public import ANNS.ChapterI.NativeGeneralCompactIntegration

/-! # Finite-dimensional actual current groups from topological good covers

The maps remain the intrinsic integrals proved bijective on general manifolds.
No chart compatibility of the good cover is required. The compact-current
statement uses the actual compact-base LF/Frechet identification.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

include O K

theorem current_finite_topological_good_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → t.inf U=⊥ ∨ ContractibleSpace (t.inf U : Opens M))
    (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) (s.sup U) q) :=
  current_finite_of_comparison c hc A O K (s.sup U)
    (finiteOn_topological_good_cover c hc A s U hgood) (comparisonOn_all_opens c hc A O K (s.sup U)) p q h

theorem global_current_finite_triangulation [CompactSpace M] {κ : Type*}
    (T : SimplicialStars.Triangulation M κ) (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q) := by
  let := global_finite_triangulation c hc A T p
  exact FiniteDimensional.of_surjective (generalIntegrationEquiv c hc A O K p q h).toLinearMap
    (generalIntegrationEquiv c hc A O K p q h).surjective

theorem compact_current_finite_triangulation [CompactSpace M] {κ : Type*}
    (T : SimplicialStars.Triangulation M κ) (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n p) := by
  let := global_finite_triangulation c hc A T p
  exact FiniteDimensional.of_surjective (generalCompactIntegrationEquiv c hc A O K p q h).toLinearMap
    (generalCompactIntegrationEquiv c hc A O K p q h).surjective

theorem compact_current_finrank [CompactSpace M] (p q : ℕ) (h : p+q=n) :
    Module.finrank ℂ (FlatPrimalDeRham.Cohomology c hc A p)=
      Module.finrank ℂ (FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n p) :=
  (generalCompactIntegrationEquiv c hc A O K p q h).finrank_eq

end ANNS.NativeFixedIntegration
