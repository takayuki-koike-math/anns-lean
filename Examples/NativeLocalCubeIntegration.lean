module

import ANNS.ChapterI.NativeOpenCubeIntegration
import ANNS.ChapterI.NativeIntegrationDegreeZero

/-! # Local integral comparison inside a possibly nontrivial flat bundle -/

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

local instance cubeIntegrationInst1 (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubeIntegrationInst2 (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubeIntegrationInst3 (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance cubeIntegrationInst4 (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance cubeIntegrationOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubeIntegrationOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubeIntegrationOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance cubeIntegrationPrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance cubeIntegrationPrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance cubeIntegrationInst5 (q : ℕ) : AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance cubeIntegrationInst6 (q : ℕ) : Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module

variable (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    (ht : Primal.Open.domain A U j=CompactCube.standardDomain n)


-- The map is the actual intrinsic integral in every complementary degree.
example (p q : ℕ) (h : p+q=n) :
    NativeOpenFlat.Cohomology c hc A U p ≃ₗ[ℂ]
      NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U q :=
  cubeIntegrationEquiv c hc A O K U j hU ht p q h

example (p q : ℕ) (h : p+q=n) (α : NativeOpenFlat.Cohomology c hc A U p) :
    cubeIntegrationEquiv c hc A O K U j hU ht p q h α=
      cohomologyMap c hc A O K U p q h α := rfl

-- On an arbitrary open of the ambient manifold the degree-zero map is
-- injective even when no cube chart for that open has been supplied.
example : Injective (cohomologyMap c hc A O K U 0 n (by omega)) :=
  cohomologyMap_zero_injective c hc A O K U
