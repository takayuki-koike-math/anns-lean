module

import ANNS.ChapterI.NativeIntegrationGlobalRepresentatives

/-! # Actual intrinsic integration on general native flat manifolds -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

open ANNS NativeFixedIntegration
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

example (p q : ℕ) (h : p+q=n) (α : FlatPrimalDeRham.cycles c hc A p) :
    globalCohomologyMap c hc A O K p q h (FlatPrimalDeRham.classOf c hc A p α)=
      FlatBundleCurrents.classOf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K q
        (globalIntegrationCycles c hc A O K p q h α) :=
  globalCohomologyMap_classOf c hc A O K p q h α

-- The representative is the previously constructed manifold integral, not
-- an abstractly chosen equivalence. The endpoint q = 0 is included.
example (α : FlatPrimalDeRham.cycles c hc A n) :
    (globalIntegrationCycles c hc A O K n 0 (by omega) α).val=
      NativeRegularCurrent.regularLM A (orderedBasis n n 0 (by omega)) volume O K α.val :=
  globalIntegrationCycles_val c hc A O K n 0 (by omega) α

-- Degree zero and test degree n use the same uniform construction.
example (α : FlatPrimalDeRham.cycles c hc A 0) :
    (globalIntegrationCycles c hc A O K 0 n (by omega) α).val=
      NativeRegularCurrent.regularLM A (orderedBasis n 0 n (by omega)) volume O K α.val :=
  globalIntegrationCycles_val c hc A O K 0 n (by omega) α
