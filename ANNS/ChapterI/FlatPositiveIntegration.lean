module

public import ANNS.ChapterI.FlatRegularCurrentDifferential
public import ANNS.ChapterI.FlatCubeZeroComparison

/-! # I.8.52: positive-degree integration induces an isomorphism

The map on representatives is the actual wedge-integral current. A smooth
primitive provides an actual current primitive with the correct sign. This
proves closedness and descent, rather than postulating a cohomology map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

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

include ht in
theorem flatPositive_unsigned_primitive (η : FlatPrimalDeRham.cycles c hc A (p+1)) :
    ∃ S : Current A K (q+1),differential A (c.nativeConnection hc A) K q S=
      c.flatRegularCurrent hc A a ha hs K (BundleConnection.leftBasis p q) η.val := by
  let : ContractibleSpace (targetOpen a) := by rw [ht]; exact CompactCube.standardDomain_contractible _
  obtain ⟨S,hS⟩ := c.flatRegularCurrent_positive_primitive hc A a ha hs K η.val η.property
  refine ⟨(-1 : ℂ)^(p+1) • S,?_⟩
  have he : differential A (c.nativeConnection hc A) K q ((-1 : ℂ)^(p+1) • S)=
      BundleConnection.currentD (p := q) A (c.nativeConnection hc A) K p S := by
    apply ContinuousLinearMap.ext
    intro β
    rfl
  exact he.trans hS

include ht in
theorem flatPositive_integral_closed (η : FlatPrimalDeRham.cycles c hc A (p+1)) :
    c.flatRegularCurrent hc A a ha hs K (BundleConnection.leftBasis p q) η.val ∈
      cycles A (c.nativeConnection hc A) K q := by
  obtain ⟨S,hS⟩ := c.flatPositive_unsigned_primitive hc A a ha hs ht K η
  rw [← hS]
  exact ContinuousDualComplex.differential_mem_cycles _
    (testDifferential_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K) q S

def flatPositiveIntegralCycles : FlatPrimalDeRham.cycles c hc A (p+1) →ₗ[ℂ]
    cycles A (c.nativeConnection hc A) K q :=
  ((c.flatRegularCurrentLM hc A a ha hs K (BundleConnection.leftBasis p q)).comp
    (FlatPrimalDeRham.cycles c hc A (p+1)).subtype).codRestrict _
      (fun η ↦ c.flatPositive_integral_closed hc A a ha hs ht K η)

theorem flatPositiveIntegralCycles_class_zero (η : FlatPrimalDeRham.cycles c hc A (p+1)) :
    classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q
      (c.flatPositiveIntegralCycles hc A a ha hs ht K η)=0 :=
  (classOf_zero_iff A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q _).mpr
    (c.flatPositive_unsigned_primitive hc A a ha hs ht K η)

def flatPositiveIntegration : FlatPrimalDeRham.Cohomology c hc A (p+1) →ₗ[ℂ]
    Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q :=
  (FlatPrimalDeRham.boundaries c hc A (p+1)).liftQ
    ((classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q).comp
      (c.flatPositiveIntegralCycles hc A a ha hs ht K))
    (fun η _ ↦ c.flatPositiveIntegralCycles_class_zero hc A a ha hs ht K η)

theorem flatPositiveIntegration_classOf (η : FlatPrimalDeRham.cycles c hc A (p+1)) :
    c.flatPositiveIntegration hc A a ha hs ht K (FlatPrimalDeRham.classOf c hc A (p+1) η)=
      classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q
        (c.flatPositiveIntegralCycles hc A a ha hs ht K η) := rfl

theorem flatPositiveIntegration_bijective : Bijective (c.flatPositiveIntegration hc A a ha hs ht K) := by
  let := c.flatCubeOrdinary_positive hc A a ha hs ht p
  let := c.flatCube_off_top hc A a ha hs ht K q (by omega)
  constructor
  · intro u v _
    exact Subsingleton.elim u v
  · intro u
    exact ⟨0,Subsingleton.elim _ _⟩

def flatPositiveIntegrationEquiv : FlatPrimalDeRham.Cohomology c hc A (p+1) ≃ₗ[ℂ]
    Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q :=
  LinearEquiv.ofBijective (c.flatPositiveIntegration hc A a ha hs ht K)
    (c.flatPositiveIntegration_bijective hc A a ha hs ht K)

end ANNS.CousinData.Cocycle
