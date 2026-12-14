module

public import ANNS.ChapterI.FlatPositiveIntegration
public import ANNS.ChapterI.DiffeomorphicFlatCube

/-! # I.8.52: the flat-coefficient comparison in all degrees

The zero-degree component is the proved intrinsic integration isomorphism.
Every positive-degree component is the unique map between the proved zero
cohomology spaces. In every complementary degree it is identified below
with the map induced by the actual wedge-integral current, including the
signed geometric-current convention. No comparison map is an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction FlatBundleCurrents

variable {ι M G : Type*} {n r : ℕ} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : a.source=univ) (ht : targetOpen a=CompactCube.standardDomain n) (K : CompactExhaustion M)

local instance : ∀ k,AddCommGroup (Tests A K k) := fun _ ↦ inferInstance
local instance : ∀ k,Module ℂ (Tests A K k) := fun _ ↦ inferInstance
local instance : ∀ k,TopologicalSpace (Tests A K k) := fun _ ↦ inferInstance
local instance : ∀ k,ContinuousSMul ℂ (Tests A K k) :=
  fun k ↦ (A.formCover (Fin k)).testSpace_continuousSMul_complex K
local instance : ∀ k,ContinuousConstSMul ℂ (Tests A K k) := fun _ ↦ inferInstance

def flatCubeIntegrationEquiv (k : ℕ) : FlatPrimalDeRham.Cohomology c hc A k ≃ₗ[ℂ]
    GeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n k := by
  cases k with
  | zero =>
    exact (c.flatCubeZeroIntegrationEquiv hc A a ha hs ht K).trans
      (ContinuousDualComplex.integerUnsignedEquivAt _ _ n n 0 (sub_self _)).symm
  | succ k =>
    letI := c.flatCubeOrdinary_positive hc A a ha hs ht k
    letI := c.flatCubeGeometric_off_zero hc A a ha hs ht K ((k+1 : ℕ) : ℤ) (by omega)
    exact LinearEquiv.ofBijective 0 ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

theorem flatCubeIntegrationEquiv_zero (u : FlatPrimalDeRham.Cohomology c hc A 0) :
    ContinuousDualComplex.integerUnsignedEquivAt _ _ n n 0 (sub_self _)
      (c.flatCubeIntegrationEquiv hc A a ha hs ht K 0 u)=
        c.flatCubeZeroIntegrationEquiv hc A a ha hs ht K u :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n n 0 (sub_self _)).apply_symm_apply _

end ANNS.CousinData.Cocycle

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction ExteriorFormalAdjoint FlatBundleCurrents

variable {ι M G : Type*} {p q r : ℕ} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Space p q) M] [IsManifold 𝓘(ℝ,Space p q) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Space p q) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M (Space p q))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Space p q) ∞ M)
    (hs : a.source=univ) (ht : targetOpen a=CompactCube.standardDomain (p+q+1)) (K : CompactExhaustion M)

local instance : ∀ k,AddCommGroup (Tests A K k) := fun _ ↦ inferInstance
local instance : ∀ k,Module ℂ (Tests A K k) := fun _ ↦ inferInstance
local instance : ∀ k,TopologicalSpace (Tests A K k) := fun _ ↦ inferInstance
local instance : ∀ k,ContinuousSMul ℂ (Tests A K k) :=
  fun k ↦ (A.formCover (Fin k)).testSpace_continuousSMul_complex K
local instance : ∀ k,ContinuousConstSMul ℂ (Tests A K k) := fun _ ↦ inferInstance

theorem flatCubeIntegrationEquiv_positive (u : FlatPrimalDeRham.Cohomology c hc A (p+1)) :
    ContinuousDualComplex.integerUnsignedEquivAt _ _ (p+q+1) q (p+1) (by omega)
      (c.flatCubeIntegrationEquiv hc A a ha hs ht K (p+1) u)=
        c.flatPositiveIntegration hc A a ha hs ht K u := by
  let := c.flatCube_off_top hc A a ha hs ht K q (by omega)
  exact Subsingleton.elim _ _

theorem flatCubeIntegrationEquiv_positive_classOf (η : FlatPrimalDeRham.cycles c hc A (p+1)) :
    ContinuousDualComplex.integerUnsignedEquivAt _ _ (p+q+1) q (p+1) (by omega)
      (c.flatCubeIntegrationEquiv hc A a ha hs ht K (p+1) (FlatPrimalDeRham.classOf c hc A (p+1) η))=
        classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q
          (c.flatPositiveIntegralCycles hc A a ha hs ht K η) :=
  c.flatCubeIntegrationEquiv_positive hc A a ha hs ht K _

end ANNS.CousinData.Cocycle

namespace ANNS.DiffeomorphicCube

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ CompactCube.standardDomain n)
    {ι : Type*} {r : ℕ} (c : CousinData.Cocycle ι M (FlatLinearGroup.LinearGroup r)) (hc : c.IsFlat)

def flatIntegrationEquiv (k : ℕ) : letI := hausdorff f
    FlatPrimalDeRham.Cohomology c hc (flatAdaptedCenters f c hc) k ≃ₗ[ℂ]
    FlatBundleCurrents.GeometricCohomology (flatAdaptedCenters f c hc)
      (c.nativeConnection hc (flatAdaptedCenters f c hc))
      (c.nativeConnection_parallel hc (flatAdaptedCenters f c hc)) (exhaustion f) n k := by
  letI := hausdorff f
  letI := simplyConnected f
  letI := ChartedSpace.locallyPathConnectedSpace (Fin n → ℝ) M
  exact c.flatCubeIntegrationEquiv hc (flatAdaptedCenters f c hc) (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) (exhaustion f) k

end ANNS.DiffeomorphicCube
