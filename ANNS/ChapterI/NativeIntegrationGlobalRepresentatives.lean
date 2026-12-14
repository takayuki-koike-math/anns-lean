module

public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeOpenFlatRestriction
public import ANNS.ChapterI.NativeOpenCurrentRestriction
public import ANNS.ChapterI.NativeOpenCurrentGlobal
public import ANNS.ChapterI.NativeOpenFlatCohomology

/-! # I.8.53: the global cohomology map is literally intrinsic integration

On every closed global native form, the global comparison has the class of
the existing partition-defined manifold integral as its representative.
This statement includes both complementary-degree endpoints and the signed
integer geometric-degree current convention.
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



local instance representativeOpenGroup : ∀ p,AddCommGroup (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance representativeOpenModule : ∀ p,Module ℂ (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance representativeOpenTopology : ∀ p,TopologicalSpace (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance representativePrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance representativePrimalModule : ∀ p,Module ℂ (Primal.Open.Space A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance representativeGlobalGroup : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance representativeGlobalModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance representativeGlobalTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance representativeGlobalSMul : ∀ p,ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance representativeGlobalConstSMul : ∀ p,ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance



local instance : ∀ p,AddCommGroup (Primal.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (Primal.Forms A p) := fun _ ↦ inferInstance

def globalOpenCycles (p : ℕ) : FlatPrimalDeRham.cycles c hc A p ≃ₗ[ℂ]
    NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A ⊤) p :=
  (NonnegativeCohomology.cyclesEquiv (NativeOpenFlat.d c hc A ⊤) (FlatPrimalDeRham.d c hc A)
    (Primal.Open.globalEquiv A)
    (fun _ α ↦ Primal.Open.globalEquiv_d A (c.nativePrimalConnection hc A) α) p).symm

def globalIntegrationCycles (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.cycles c hc A p →ₗ[ℂ]
    FlatBundleCurrents.cycles A (c.nativeConnection hc A) K q :=
  (ContinuousDualComplex.transposeCycles (FlatBundleCurrents.testDifferential A (c.nativeConnection hc A) K)
    (openTestD A (c.nativeConnection hc A) ⊤)
    (fun k ↦ ((A.formCover (Fin k)).openTopEquiv K).symm.toContinuousLinearMap)
    (fun _ _ ↦ rfl) q).comp
      ((integrationCycles c hc A O K ⊤ p q h).comp (globalOpenCycles c hc A p).toLinearMap)

theorem globalIntegrationCycles_val (p q : ℕ) (h : p+q=n) (α : FlatPrimalDeRham.cycles c hc A p) :
    (globalIntegrationCycles c hc A O K p q h α).val=
      NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val := by
  apply ContinuousLinearMap.ext
  intro f
  change NativeRegularCurrent.openCurrent A (orderedBasis n p q h) volume O K ⊤
    (globalOpenCycles c hc A p α).val (((A.formCover (Fin q)).openTopEquiv K).symm f)=_
  rw [NativeRegularCurrent.openCurrent_top]
  change NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val
    ((A.formCover (Fin q)).openTopEquiv K (((A.formCover (Fin q)).openTopEquiv K).symm f))=_
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem globalCohomologyMap_classOf (p q : ℕ) (h : p+q=n) (α : FlatPrimalDeRham.cycles c hc A p) :
    globalCohomologyMap c hc A O K p q h (FlatPrimalDeRham.classOf c hc A p α)=
      FlatBundleCurrents.classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q
        (globalIntegrationCycles c hc A O K p q h α) := rfl

theorem globalGeometricCohomologyMap_classOf (p q : ℕ) (h : p+q=n)
    (α : FlatPrimalDeRham.cycles c hc A p) :
    ContinuousDualComplex.integerUnsignedEquivAt _ _ n q p (by omega)
      (globalGeometricCohomologyMap c hc A O K p q h (FlatPrimalDeRham.classOf c hc A p α))=
        FlatBundleCurrents.classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q
          (globalIntegrationCycles c hc A O K p q h α) :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n q p (by omega)).apply_symm_apply _

end ANNS.NativeFixedIntegration
