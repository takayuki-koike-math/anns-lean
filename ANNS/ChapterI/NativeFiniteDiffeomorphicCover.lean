module

public import ANNS.ChapterI.NativeDiffeomorphicCubeIntegration
public import ANNS.ChapterI.NativeIntegrationFiniteCover

/-! # I.8.53 on finite covers by genuine smooth cube domains

Intersections may have arbitrary coordinate shapes, provided their displayed
local diffeomorphisms identify them with the cube. All comparison maps remain
the original intrinsic integral. The cover and its geometric maps are data;
no cohomological conclusion is part of those data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

def HasDiffeomorphicCubeChart (U : Opens M) : Prop :=
  ∃ j : A.Index,(U : Set M) ⊆ (A.chart j).source ∧
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      LocalDiffeomorphism.source e=Primal.Open.domain A U j ∧
      LocalDiffeomorphism.target e=CompactCube.standardDomain n

theorem comparisonOn_diffeomorphic_cube (U : Opens M)
    (hU : HasDiffeomorphicCubeChart c hc A U) : ComparisonOn c hc A O K U := by
  obtain ⟨j,hj,e,he,hi,hs,ht⟩ := hU
  exact fun p q h ↦ diffeomorphicCube_bijective c hc A O K U j hj e he hi hs ht p q h

theorem comparisonOn_finite_diffeomorphic_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasDiffeomorphicCubeChart c hc A (t.inf U)) :
    ComparisonOn c hc A O K (s.sup U) := by
  apply comparisonOn_finset c hc A O K s U
  intro t ht hs
  rcases hgood t ht hs with he | he
  · rw [he]
    exact comparisonOn_bot c hc A O K
  · exact comparisonOn_diffeomorphic_cube c hc A O K (t.inf U) he

def finiteDiffeomorphicIntegrationEquiv {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasDiffeomorphicCubeChart c hc A (t.inf U))
    (p q : ℕ) (h : p+q=n) : NativeOpenFlat.Cohomology c hc A (s.sup U) p ≃ₗ[ℂ]
      NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) (s.sup U) q :=
  LinearEquiv.ofBijective (cohomologyMap c hc A O K (s.sup U) p q h)
    (comparisonOn_finite_diffeomorphic_cover c hc A O K s U hgood p q h)

theorem globalCohomologyMap_finite_diffeomorphic_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasDiffeomorphicCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) : Bijective (globalCohomologyMap c hc A O K p q h) := by
  apply globalCohomologyMap_bijective c hc A O K
  rw [← hcover]
  exact comparisonOn_finite_diffeomorphic_cover c hc A O K s U hgood

def globalFiniteDiffeomorphicIntegrationEquiv {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasDiffeomorphicCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K q :=
  LinearEquiv.ofBijective (globalCohomologyMap c hc A O K p q h)
    (globalCohomologyMap_finite_diffeomorphic_cover c hc A O K s U hgood hcover p q h)

theorem globalFiniteDiffeomorphicIntegrationEquiv_apply {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasDiffeomorphicCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) (a : FlatPrimalDeRham.Cohomology c hc A p) :
    globalFiniteDiffeomorphicIntegrationEquiv c hc A O K s U hgood hcover p q h a=
      globalCohomologyMap c hc A O K p q h a := rfl

end ANNS.NativeFixedIntegration
