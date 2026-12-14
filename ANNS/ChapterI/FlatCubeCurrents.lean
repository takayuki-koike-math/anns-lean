module

public import ANNS.ChapterI.FlatGaugeLF
public import ANNS.ChapterI.FiniteCoefficientBidual
public import ANNS.ChapterI.StandardCubeCurrentClasses

/-! # Native flat-coefficient LF-current cohomology on a full cube chart

The proved LF cochain equivalence is transposed. Thus the actual native
current quotient has one copy of the original coefficient space in geometric
degree zero and is zero otherwise. The coefficient map is canonical bidual
evaluation, and its representatives are the actual Bochner integral currents.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.FlatCoefficientTests

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def equalDomain (U V : Opens E) (h : U=V) (p : ℕ) :
    CompactDeRham.Space (F := F) U p ≃L[ℂ] CompactDeRham.Space (F := F) V p :=
  h ▸ ContinuousLinearEquiv.refl ℂ _

theorem equalDomain_apply (U V : Opens E) (h : U=V) (p : ℕ)
    (η : CompactDeRham.Space (F := F) U p) (x : E) : equalDomain U V h p η x=η x := by
  subst V
  rfl

theorem equalDomain_d (U V : Opens E) (h : U=V) (p : ℕ)
    (η : CompactDeRham.Space (F := F) U p) :
    equalDomain U V h (p+1) (CompactDeRham.d U p η)=CompactDeRham.d V p (equalDomain U V h p η) := by
  subst V
  rfl

end ANNS.FlatCoefficientTests

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction BundleConnection FlatBundleCurrents

variable {ι M G : Type*} {n r : ℕ} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : a.source=univ) (ht : targetOpen a=CompactCube.standardDomain n) (K : CompactExhaustion M)

local instance instFlatCubeTestAdd : ∀ p,AddCommGroup (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatCubeTestModule : ∀ p,Module ℂ (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatCubeTestTopology : ∀ p,TopologicalSpace (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatCubeTestSMul : ∀ p,ContinuousSMul ℂ (Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance instFlatCubeTestConstSMul : ∀ p,ContinuousConstSMul ℂ (Tests A K p) := fun _ ↦ inferInstance

def flatCubeTests (p : ℕ) : Tests A K p ≃L[ℂ]
    CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p :=
  (c.flatTestContinuousEquiv hc A a ha hs K).trans (FlatCoefficientTests.equalDomain _ _ ht p)

omit [T2Space M] in
theorem flatCubeTests_apply (p : ℕ) (η : Tests A K p) (y : Fin n → ℝ) :
    c.flatCubeTests hc A a ha hs ht K p η y=c.flatToOpen hc A a ha η.val y :=
  FlatCoefficientTests.equalDomain_apply _ _ ht p _ y

theorem flatCubeTests_d (p : ℕ) (η : Tests A K p) :
    c.flatCubeTests hc A a ha hs ht K (p+1) (testDifferential A (c.nativeConnection hc A) K p η)=
      CompactDeRham.d (CompactCube.standardDomain n) p (c.flatCubeTests hc A a ha hs ht K p η) := by
  change FlatCoefficientTests.equalDomain _ _ ht (p+1)
    (c.flatTestContinuousEquiv hc A a ha hs K (testDCLM A (c.nativeConnection hc A) K η))=_
  rw [c.flatTestContinuousEquiv_d,FlatCoefficientTests.equalDomain_d]
  rfl

theorem flatCubeTests_symm_d (p : ℕ)
    (θ : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p) :
    (c.flatCubeTests hc A a ha hs ht K (p+1)).symm (CompactDeRham.d (CompactCube.standardDomain n) p θ)=
      testDifferential A (c.nativeConnection hc A) K p ((c.flatCubeTests hc A a ha hs ht K p).symm θ) := by
  apply (c.flatCubeTests hc A a ha hs ht K (p+1)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,c.flatCubeTests_d,ContinuousLinearEquiv.apply_symm_apply]

def flatCubeCurrentCohomology (p : ℕ) :
    EuclideanCurrents.Cohomology (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p ≃ₗ[ℂ]
      Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K p :=
  ContinuousDualComplex.cohomologyEquiv (testDifferential A (c.nativeConnection hc A) K)
    (fun p ↦ ExteriorDerivative.testD (Fin n → ℝ) ((Fin r → ℂ) →L[ℂ] ℂ) p (CompactCube.standardDomain n))
    (testDifferential_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K)
    (fun p ↦ ExteriorDerivative.testD_comp_testD (Fin n → ℝ) ((Fin r → ℂ) →L[ℂ] ℂ) p (CompactCube.standardDomain n))
    (fun p ↦ (c.flatCubeTests hc A a ha hs ht K p).toContinuousLinearMap)
    (fun p η ↦ (c.flatCubeTests_d hc A a ha hs ht K p η).symm)
    (fun p ↦ (c.flatCubeTests hc A a ha hs ht K p).symm.toContinuousLinearMap)
    (fun p θ ↦ (c.flatCubeTests_symm_d hc A a ha hs ht K p θ).symm)
    (fun p θ ↦ (c.flatCubeTests hc A a ha hs ht K p).apply_symm_apply θ)
    (fun p η ↦ (c.flatCubeTests hc A a ha hs ht K p).symm_apply_apply η) p

def flatCubeTopEquiv : Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n ≃ₗ[ℂ]
    (Fin r → ℂ) :=
  (c.flatCubeCurrentCohomology hc A a ha hs ht K n).symm.trans
    ((CompactCube.Coefficients.standardCubeTopEquiv ((Fin r → ℂ) →L[ℂ] ℂ) n).trans
      (FiniteCoefficientCurrents.canonicalBidualEquiv r).symm)

include a ha hs ht in
theorem flatCube_off_top (p : ℕ) (hp : p ≠ n) :
    Subsingleton (Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K p) := by
  let := EuclideanCurrents.standardCube_off_top (F := (Fin r → ℂ) →L[ℂ] ℂ) n p hp
  exact ⟨fun u v ↦ (c.flatCubeCurrentCohomology hc A a ha hs ht K p).symm.injective (Subsingleton.elim _ _)⟩

def flatCubeIntegralCurrent (v : Fin r → ℂ) : Current A K n :=
  (CompactCube.standardConstantCurrent ((Fin r → ℂ) →L[ℂ] ℂ) n
    (FiniteCoefficientCurrents.canonicalBidualEquiv r v)).comp
      (c.flatCubeTests hc A a ha hs ht K n).toContinuousLinearMap

theorem flatCubeIntegralCurrent_closed (v : Fin r → ℂ) :
    c.flatCubeIntegralCurrent hc A a ha hs ht K v ∈ cycles A (c.nativeConnection hc A) K n :=
  ContinuousDualComplex.transpose_mem_cycles (testDifferential A (c.nativeConnection hc A) K)
    (fun p ↦ ExteriorDerivative.testD (Fin n → ℝ) ((Fin r → ℂ) →L[ℂ] ℂ) p (CompactCube.standardDomain n))
    (fun p ↦ (c.flatCubeTests hc A a ha hs ht K p).toContinuousLinearMap)
    (fun p η ↦ (c.flatCubeTests_d hc A a ha hs ht K p η).symm) n
    ⟨_,CompactCube.standardConstantCurrent_mem_cycles ((Fin r → ℂ) →L[ℂ] ℂ) n _⟩

def flatCubeIntegralClass (v : Fin r → ℂ) :
    Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n :=
  classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n
    ⟨_,c.flatCubeIntegralCurrent_closed hc A a ha hs ht K v⟩

theorem flatCubeTopEquiv_integral (v : Fin r → ℂ) :
    c.flatCubeTopEquiv hc A a ha hs ht K (c.flatCubeIntegralClass hc A a ha hs ht K v)=v := by
  change (FiniteCoefficientCurrents.canonicalBidualEquiv r).symm
    (CompactCube.Coefficients.standardCubeTopEquiv ((Fin r → ℂ) →L[ℂ] ℂ) n
      ((c.flatCubeCurrentCohomology hc A a ha hs ht K n).symm
        (c.flatCubeCurrentCohomology hc A a ha hs ht K n
          (CompactCube.standardConstantClass ((Fin r → ℂ) →L[ℂ] ℂ) n
            (FiniteCoefficientCurrents.canonicalBidualEquiv r v)))))=v
  rw [LinearEquiv.symm_apply_apply,CompactCube.standardCubeTopEquiv_constant,LinearEquiv.symm_apply_apply]

theorem flatCubeIntegralClass_bijective : Bijective (c.flatCubeIntegralClass hc A a ha hs ht K) := by
  have he : c.flatCubeIntegralClass hc A a ha hs ht K=(c.flatCubeTopEquiv hc A a ha hs ht K).symm := by
    funext v
    apply (c.flatCubeTopEquiv hc A a ha hs ht K).injective
    rw [c.flatCubeTopEquiv_integral,LinearEquiv.apply_symm_apply]
  rw [he]
  exact (c.flatCubeTopEquiv hc A a ha hs ht K).symm.bijective

end ANNS.CousinData.Cocycle
