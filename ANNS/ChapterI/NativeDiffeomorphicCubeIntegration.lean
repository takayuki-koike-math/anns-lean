module

public import ANNS.ChapterI.NativeOpenDiffeomorphicCube
public import ANNS.ChapterI.NativeIntegrationDegreeZero

/-! # Actual intrinsic integration on a locally diffeomorphic cube

The isomorphism is the original intrinsic integration map. In degree zero,
its already proved injectivity and the two actual finite-dimensional
calculations give surjectivity. Positive degrees vanish on both sides.
No change-of-variables identity or comparison isomorphism is assumed.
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
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hs : LocalDiffeomorphism.source e=Primal.Open.domain A U j)
    (ht : LocalDiffeomorphism.target e=CompactCube.standardDomain n)

include hU he hi hs ht in
theorem diffeomorphicCube_zero_bijective :
    Bijective (cohomologyMap c hc A O K U 0 n (by omega)) := by
  let a := NativeOpenFlat.diffeomorphicCubeZeroEquiv c hc A U j hU e he hi hs ht
  let b := NativeOpenFlat.diffeomorphicCubeTopEquiv c hc A U j hU e he hi hs ht
  let L : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    b.toLinearMap.comp ((cohomologyMap c hc A O K U 0 n (by omega)).comp a.symm.toLinearMap)
  have hL : Injective L := b.injective.comp ((cohomologyMap_zero_injective c hc A O K U).comp a.symm.injective)
  have hsL : Surjective L := LinearMap.injective_iff_surjective.mp hL
  refine ⟨cohomologyMap_zero_injective c hc A O K U,?_⟩
  intro z
  obtain ⟨v,hv⟩ := hsL (b z)
  exact ⟨a.symm v,b.injective hv⟩

include hU he hi hs ht in
theorem diffeomorphicCube_bijective (p q : ℕ) (h : p+q=n) :
    Bijective (cohomologyMap c hc A O K U p q h) := by
  cases p with
  | zero =>
    have hq : q=n := by omega
    subst q
    exact diffeomorphicCube_zero_bijective c hc A O K U j hU e he hi hs ht
  | succ p =>
    let : Subsingleton (NativeOpenFlat.Cohomology c hc A U (p+1)) :=
      NativeOpenFlat.diffeomorphicCube_positive c hc A U j hU e he hi hs ht p
    let : Subsingleton (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U q) :=
      NativeOpenFlat.diffeomorphicCube_off_top c hc A U j hU e he hi hs ht q (by omega)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

def diffeomorphicCubeIntegrationEquiv (p q : ℕ) (h : p+q=n) :
    NativeOpenFlat.Cohomology c hc A U p ≃ₗ[ℂ]
      NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q :=
  LinearEquiv.ofBijective (cohomologyMap c hc A O K U p q h)
    (diffeomorphicCube_bijective c hc A O K U j hU e he hi hs ht p q h)

theorem diffeomorphicCubeIntegrationEquiv_apply (p q : ℕ) (h : p+q=n)
    (z : NativeOpenFlat.Cohomology c hc A U p) :
    diffeomorphicCubeIntegrationEquiv c hc A O K U j hU e he hi hs ht p q h z=
      cohomologyMap c hc A O K U p q h z := rfl

end ANNS.NativeFixedIntegration
