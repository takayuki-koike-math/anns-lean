module

public import ANNS.ChapterI.NativeIntegrationLocalResolutions
public import ANNS.ChapterI.LinearOpenComplexComparison

/-! # I.8.53: intrinsic integration on arbitrary smooth-cube covers

There is no finiteness assumption on the cover. Every nonempty intersection
has a displayed adapted smooth cube chart; this is purely geometric data.
All local, Cech, total, and global comparison maps are proved, and the final
map is the original intrinsic integration map with nontrivial flat coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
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
    {κ : Type*} (U : κ → Opens M)
    (hgood : ∀ p (t : Fin (p+1) → κ),intersection U t=⊥ ∨
      HasDiffeomorphicCubeChart c hc A (intersection U t))

include hgood in
theorem integrationTotal_bijective_diffeomorphic_cover (q : ℕ) :
    Bijective ((integrationDiagramHom c hc A O K U).totalMap q) := by
  apply LinearOpenComplex.totalMap_bijective_of_local (NativePrimalPresheaf.presheaf A)
    (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
    (fun p W α ↦ NativeOpenFlat.d_square c hc A W p α) U
    (NativeGeometricCurrents.presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (NativeGeometricCurrents.presheafD A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (fun p W T ↦ NativeGeometricCurrents.d_square A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n W p T)
    (integrationPresheaf c hc A O K) (fun p W α ↦ geometricIntegration_d c hc A O K W p α)
  · intro p t k
    exact primal_positive_of_cube_or_empty c hc A (intersection U t) (hgood p t) k
  · intro p t k
    exact geometric_positive_of_cube_or_empty c hc A (intersection U t) (hgood p t) k
  · intro p t
    exact integration_zero_of_cube_or_empty c hc A O K (intersection U t) (hgood p t)

include hgood in
theorem comparisonOn_arbitrary_diffeomorphic_cover : ComparisonOn c hc A O K (ambient U) := by
  intro p q h
  apply (integrationNonnegative_bijective_iff c hc A O K (ambient U) p q h).mp
  exact integrationNonnegative_bijective_of_total c hc A O K U p
    (integrationTotal_bijective_diffeomorphic_cover c hc A O K U hgood p)

def arbitraryDiffeomorphicIntegrationEquiv (p q : ℕ) (h : p+q=n) :
    NativeOpenFlat.Cohomology c hc A (ambient U) p ≃ₗ[ℂ]
      NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) (ambient U) q :=
  LinearEquiv.ofBijective (cohomologyMap c hc A O K (ambient U) p q h)
    (comparisonOn_arbitrary_diffeomorphic_cover c hc A O K U hgood p q h)

theorem arbitraryDiffeomorphicIntegrationEquiv_apply (p q : ℕ) (h : p+q=n)
    (x : NativeOpenFlat.Cohomology c hc A (ambient U) p) :
    arbitraryDiffeomorphicIntegrationEquiv c hc A O K U hgood p q h x=
      cohomologyMap c hc A O K (ambient U) p q h x := rfl

include hgood in
theorem globalCohomologyMap_arbitrary_diffeomorphic_cover (hcover : ambient U=⊤)
    (p q : ℕ) (h : p+q=n) : Bijective (globalCohomologyMap c hc A O K p q h) := by
  apply globalCohomologyMap_bijective c hc A O K
  rw [← hcover]
  exact comparisonOn_arbitrary_diffeomorphic_cover c hc A O K U hgood

def globalArbitraryDiffeomorphicIntegrationEquiv (hcover : ambient U=⊤)
    (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K q :=
  LinearEquiv.ofBijective (globalCohomologyMap c hc A O K p q h)
    (globalCohomologyMap_arbitrary_diffeomorphic_cover c hc A O K U hgood hcover p q h)

theorem globalArbitraryDiffeomorphicIntegrationEquiv_apply (hcover : ambient U=⊤)
    (p q : ℕ) (h : p+q=n) (x : FlatPrimalDeRham.Cohomology c hc A p) :
    globalArbitraryDiffeomorphicIntegrationEquiv c hc A O K U hgood hcover p q h x=
      globalCohomologyMap c hc A O K p q h x := rfl

end ANNS.NativeFixedIntegration
