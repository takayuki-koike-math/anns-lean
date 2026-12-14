module

public import ANNS.ChapterI.NativeGeneralIntegration
public import ANNS.ChapterI.NativeCompactIntegration
public import ANNS.ChapterI.BundleCompactCurrentEquiv
public import ANNS.ChapterI.FiniteCoverInduction
public import ANNS.ChapterI.NativeOpenCubeIntegration
public import ANNS.ChapterI.NativeIntegrationGlobalRepresentatives
public import ANNS.ChapterI.NativeCurrentMayerVietorisEndpoint
public import Mathlib.Algebra.FiveLemma
public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeFlatQuotientNaturality
public import ANNS.ChapterI.NativeSignedQuotientNaturality
public import ANNS.ChapterI.NativeSignedHomologyRepresentatives
public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients

/-! # General compact-base intrinsic integration into compact currents

The general ordinary-current theorem and the proved compact-base identity
of LF tests with all smooth tests give the actual compact-current comparison.
No geometric cover is supplied, and the signed integer degrees are retained.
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

local instance generalCompactBaseIntegrationDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance generalCompactBaseIntegrationDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance generalCompactBaseIntegrationDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance generalCompactBaseIntegrationDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance generalCompactBaseIntegrationDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance generalCompactBaseIntegrationDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance generalCompactBaseIntegrationDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance generalCompactBaseIntegrationDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance generalCompactBaseIntegrationDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance generalCompactBaseIntegrationDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance generalCompactBaseIntegrationDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance generalCompactBaseIntegrationDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance generalCompactBaseIntegrationDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module


local instance generalCompactBaseIntegrationFlatGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.addCommGroup _
local instance generalCompactBaseIntegrationFlatModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.module _
local instance generalCompactBaseIntegrationCurrentGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.addCommGroup _
local instance generalCompactBaseIntegrationCurrentModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.module _




variable [CompactSpace M]

local instance generalCompactIntegrationSmoothAdd : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance generalCompactIntegrationSmoothModule : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance generalCompactIntegrationSmoothTopology : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance generalCompactIntegrationGlobalAdd : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance generalCompactIntegrationGlobalModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance generalCompactIntegrationGlobalTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance

theorem compactCohomologyMap_bijective_general (p q : ℕ) (h : p+q=n) :
    Bijective (compactCohomologyMap c hc A O K p q h) :=
  compactCohomologyMap_bijective_of_global c hc A O K p q h
    (globalCohomologyMap_bijective_general c hc A O K p q h)

theorem compactGeometricCohomologyMap_bijective_general (p q : ℕ) (h : p+q=n) :
    Bijective (compactGeometricCohomologyMap c hc A O K p q h) :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n q p (by omega)).symm.bijective.comp
    (compactCohomologyMap_bijective_general c hc A O K p q h)

def generalCompactIntegrationEquiv (p q : ℕ) (h : p+q=n) :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n p :=
  LinearEquiv.ofBijective (compactGeometricCohomologyMap c hc A O K p q h)
    (compactGeometricCohomologyMap_bijective_general c hc A O K p q h)

theorem generalCompactIntegrationEquiv_apply (p q : ℕ) (h : p+q=n)
    (x : FlatPrimalDeRham.Cohomology c hc A p) :
    generalCompactIntegrationEquiv c hc A O K p q h x=compactGeometricCohomologyMap c hc A O K p q h x := rfl

end ANNS.NativeFixedIntegration
