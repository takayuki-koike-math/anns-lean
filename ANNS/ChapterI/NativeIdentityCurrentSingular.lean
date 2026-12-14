module

public import ANNS.ChapterI.NativeGeneralIntegration
public import ANNS.ChapterI.SmoothSingularDimension

/-! # I.8.55: general-manifold current and ordinary singular cohomology

The actual intrinsic integration comparison and the actual scalar period
map identify the original LF-current quotient with ordinary singular
cohomology. Geometric integer degree, both endpoints, and the zero range
above dimension are included. No geometric good cover is supplied.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeIdentityFlat
open BundleConnection NativeFixedIntegration

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance identityCurrentModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance identityCurrentModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance identityCurrentModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance identityCurrentFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin 1 → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance identityCurrentTestsGroup : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance identityCurrentTestsModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance identityCurrentTestsTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance identityCurrentTestsSMul : ∀ p,ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance identityCurrentTestsConstSMul : ∀ p,ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance

def currentOrdinaryEquiv (p q : ℕ) (h : p+q=n) :
    FlatBundleCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q ≃ₗ[ℂ]
      AlgebraicTopology.SingularCohomology M ℂ p :=
  (generalIntegrationEquiv c hc A O K p q h).symm.trans
    ((scalarCohomologyEquiv c hc A ht D p).trans (SmoothSingular.deRhamOrdinaryPeriodEquiv D p))

theorem currentOrdinaryEquiv_integration (p q : ℕ) (h : p+q=n)
    (x : FlatPrimalDeRham.Cohomology c hc A p) :
    currentOrdinaryEquiv c hc A ht O K D p q h (globalCohomologyMap c hc A O K p q h x)=
      SmoothSingular.ordinaryPeriodCohomology D p (scalarCohomologyEquiv c hc A ht D p x) := by
  change SmoothSingular.deRhamOrdinaryPeriodEquiv D p (scalarCohomologyEquiv c hc A ht D p
    ((generalIntegrationEquiv c hc A O K p q h).symm (generalIntegrationEquiv c hc A O K p q h x)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

def geometricCurrentOrdinaryEquiv (p : ℕ) :
    FlatBundleCurrents.GeometricCohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K n p ≃ₗ[ℂ] AlgebraicTopology.SingularCohomology M ℂ p := by
  by_cases hp : p≤n
  · exact (ContinuousDualComplex.integerUnsignedEquivAt _ _ n (n-p) p (by omega)).trans
      (currentOrdinaryEquiv c hc A ht O K D p (n-p) (by omega))
  · let : Subsingleton (FlatBundleCurrents.GeometricCohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K n p) :=
      FlatBundleCurrents.geometric_above A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K n p (by omega)
    let : Subsingleton (AlgebraicTopology.SingularCohomology M ℂ p) :=
      SmoothSingular.ordinaryCohomology_above_dimension D p (by simpa using Nat.lt_of_not_ge hp)
    exact LinearEquiv.ofSubsingleton _ _

end ANNS.NativeIdentityFlat
