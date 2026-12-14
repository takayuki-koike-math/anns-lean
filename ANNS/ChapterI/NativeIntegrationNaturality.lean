module

public import ANNS.ChapterI.NativeIntegrationCohomology
public import ANNS.ChapterI.NativeOpenFlatRestriction
public import ANNS.ChapterI.NativeOpenCurrentRestriction
public import ANNS.ChapterI.NativeOpenCurrentGlobal
public import ANNS.ChapterI.NativeOpenFlatCohomology

/-! # I.8.53: restriction, exhaustion independence, and the global integration map

The quotient map is induced by the intrinsic integral on actual bundle
forms. Its restriction squares commute and changing the auxiliary compact
exhaustion gives exactly the same map on the open LF-current quotient.
The top-open comparison connects it to the previously defined global
flat-bundle de Rham and current cohomology spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance naturalityOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance naturalityOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance naturalityOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance naturalityPrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance naturalityPrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance naturalityGlobalGroup : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance naturalityGlobalModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance naturalityGlobalTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance naturalityGlobalSMul : ∀ p,ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance naturalityGlobalConstSMul : ∀ p,ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance


theorem cohomologyMap_restriction (V : Opens M) (hUV : U ≤ V) (p q : ℕ) (h : p+q=n)
    (x : NativeOpenFlat.Cohomology c hc A V p) :
    cohomologyMap c hc A O K U p q h (NativeOpenFlat.cohomologyRestriction c hc A U V hUV p x)=
      NativeOpenCurrents.cohomologyRestriction A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U V hUV q (cohomologyMap c hc A O K V p q h x) := by
  refine Quotient.inductionOn x (fun α ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact integration_restriction c hc A O K U V hUV p q h α.val

theorem cohomologyMap_change_exhaustion (L : CompactExhaustion M) (p q : ℕ) (h : p+q=n)
    (x : NativeOpenFlat.Cohomology c hc A U p) :
    cohomologyMap c hc A O K U p q h x=cohomologyMap c hc A O L U p q h x := by
  refine Quotient.inductionOn x (fun α ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1

omit U in
def globalCohomologyMap (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p →ₗ[ℂ]
    FlatBundleCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q :=
  (NativeOpenCurrents.topCohomologyEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K q).toLinearMap.comp
      ((cohomologyMap c hc A O K ⊤ p q h).comp
        (NativeOpenFlat.topCohomologyEquiv c hc A p).symm.toLinearMap)

omit U in
def globalGeometricCohomologyMap (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p →ₗ[ℂ]
    FlatBundleCurrents.GeometricCohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K n p :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n q p (by omega)).symm.toLinearMap.comp
    (globalCohomologyMap c hc A O K p q h)

omit U in
theorem globalCohomologyMap_open (p q : ℕ) (h : p+q=n) (x : NativeOpenFlat.Cohomology c hc A ⊤ p) :
    globalCohomologyMap c hc A O K p q h (NativeOpenFlat.topCohomologyEquiv c hc A p x)=
      NativeOpenCurrents.topCohomologyEquiv A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K q (cohomologyMap c hc A O K ⊤ p q h x) := by
  change NativeOpenCurrents.topCohomologyEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K q (cohomologyMap c hc A O K ⊤ p q h
    ((NativeOpenFlat.topCohomologyEquiv c hc A p).symm ((NativeOpenFlat.topCohomologyEquiv c hc A p) x)))=_
  rw [LinearEquiv.symm_apply_apply]

end ANNS.NativeFixedIntegration
