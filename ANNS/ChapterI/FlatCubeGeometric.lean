module

public import ANNS.ChapterI.FlatCubeCurrents

/-! # The flat cube computation in every geometric integer degree

The result applies to the already constructed signed integer current complex,
including both endpoints, negative degrees, dimension zero and rank zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped ContDiff Manifold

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

local instance instFlatGeomTestAdd : ∀ p,AddCommGroup (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatGeomTestModule : ∀ p,Module ℂ (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatGeomTestTopology : ∀ p,TopologicalSpace (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatGeomTestSMul : ∀ p,ContinuousSMul ℂ (Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance instFlatGeomTestConstSMul : ∀ p,ContinuousConstSMul ℂ (Tests A K p) := fun _ ↦ inferInstance

def flatCubeGeometricZeroEquiv :
    GeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n 0 ≃ₗ[ℂ]
      (Fin r → ℂ) :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n n 0 (sub_self _)).trans
    (c.flatCubeTopEquiv hc A a ha hs ht K)

include a ha hs ht in
theorem flatCubeGeometric_off_zero (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (GeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n q) := by
  by_cases hb : (n : ℤ)<q
  · exact geometric_above A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n q hb
  · let p := ((n : ℤ)-q).toNat
    have he : (n : ℤ)-(p : ℤ)=q := by dsimp [p]; omega
    have hp : p ≠ n := by omega
    let := c.flatCube_off_top hc A a ha hs ht K p hp
    let e : GeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n q ≃ₗ[ℂ]
        Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K p :=
      ContinuousDualComplex.integerUnsignedEquivAt _ _ n p q he
    exact ⟨fun u v ↦ e.injective (Subsingleton.elim _ _)⟩

end ANNS.CousinData.Cocycle
