module

public import ANNS.ChapterI.NativeChartRectangleCover
public import ANNS.ChapterI.NativeIntegrationLocalComparison

/-! # I.8.53: intrinsic integration on a general manifold with flat coefficients

No good cover, triangulation, local primitive, gluing map, or comparison
isomorphism is supplied. Adapted chart covers and their rectangle refinements
are constructed. The map is the original oriented intrinsic integral on the
genuine bundle and LF-current complexes. Arbitrary open subsets are included.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal NativeCechForms

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

def openChartCover (W : Opens M) (j : A.Index) : Opens M :=
  W ⊓ ⟨(A.chart j).source,(A.chart j).open_source⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem openChartCover_ambient (W : Opens M) : ambient (openChartCover c hc A W)=W := by
  apply le_antisymm
  · intro x hx
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
    exact hj.1
  · intro x hx
    obtain ⟨j,hj⟩ := A.modelCover.covers x
    exact Opens.mem_iSup.mpr ⟨j,hx,hj⟩

theorem comparisonOn_all_opens (W : Opens M) : ComparisonOn c hc A O K W := by
  have H := comparisonOn_of_intersection_comparisons c hc A O K (openChartCover c hc A W)
    (fun p t ↦ comparisonOn_chart_domain c hc A O K
      (intersection (openChartCover c hc A W) t) (t 0) (fun _ hx ↦ (hx 0).2))
  rw [openChartCover_ambient] at H
  exact H

theorem cohomologyMap_bijective_general (W : Opens M) (p q : ℕ) (h : p+q=n) :
    Bijective (cohomologyMap c hc A O K W p q h) :=
  comparisonOn_all_opens c hc A O K W p q h

def openGeneralIntegrationEquiv (W : Opens M) (p q : ℕ) (h : p+q=n) :
    NativeOpenFlat.Cohomology c hc A W p ≃ₗ[ℂ]
      NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) W q :=
  LinearEquiv.ofBijective (cohomologyMap c hc A O K W p q h)
    (cohomologyMap_bijective_general c hc A O K W p q h)

theorem openGeneralIntegrationEquiv_apply (W : Opens M) (p q : ℕ) (h : p+q=n)
    (x : NativeOpenFlat.Cohomology c hc A W p) :
    openGeneralIntegrationEquiv c hc A O K W p q h x=cohomologyMap c hc A O K W p q h x := rfl

theorem globalCohomologyMap_bijective_general (p q : ℕ) (h : p+q=n) :
    Bijective (globalCohomologyMap c hc A O K p q h) :=
  globalCohomologyMap_bijective c hc A O K (comparisonOn_all_opens c hc A O K ⊤) p q h

def generalIntegrationEquiv (p q : ℕ) (h : p+q=n) :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K q :=
  LinearEquiv.ofBijective (globalCohomologyMap c hc A O K p q h)
    (globalCohomologyMap_bijective_general c hc A O K p q h)

theorem generalIntegrationEquiv_apply (p q : ℕ) (h : p+q=n)
    (x : FlatPrimalDeRham.Cohomology c hc A p) :
    generalIntegrationEquiv c hc A O K p q h x=globalCohomologyMap c hc A O K p q h x := rfl

end ANNS.NativeFixedIntegration
