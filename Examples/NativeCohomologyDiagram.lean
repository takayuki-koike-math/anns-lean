module

import ANNS.ChapterI.NativeIntegrationConnectingDiagram

/-! # Using integration compatibility with the actual exact sequence

The example combines the commuting connecting square with exactness to
show that an integrated connecting class restricts to zero on both opens.
-/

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

local instance exampleIntegrationDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance exampleIntegrationDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance exampleIntegrationDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance exampleIntegrationDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance exampleIntegrationDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance exampleIntegrationDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance exampleIntegrationDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance exampleIntegrationDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance exampleIntegrationDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance exampleIntegrationDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance exampleIntegrationDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance exampleIntegrationDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance exampleIntegrationDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module

example (U V : Opens M) (p q : ℕ) (h : n=p+q+1)
    (x : NativeOpenFlat.Cohomology c hc A (U ⊓ V) p) :
    NativeOpenSignedCurrents.restrictionOnQuotients A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U V q
      (cohomologyMap c hc A O K (U ⊔ V) (p+1) q (by omega)
        (NativeOpenFlat.connectingOnQuotients c hc A U V p x))=0 := by
  have he := congrArg (fun f ↦ f x) (cohomologyMap_connecting c hc A O K U V p q h)
  change cohomologyMap c hc A O K (U ⊔ V) (p+1) q (by omega)
      (NativeOpenFlat.connectingOnQuotients c hc A U V p x)=
    NativeOpenSignedCurrents.connectingOnQuotients A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U V q
      (cohomologyMap c hc A O K (U ⊓ V) p (q+1) (by omega) x) at he
  rw [he]
  change _ ∈ (NativeOpenSignedCurrents.restrictionOnQuotients A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n U V q).ker
  rw [← NativeOpenSignedCurrents.exact_quotients_at_union]
  exact ⟨cohomologyMap c hc A O K (U ⊓ V) p (q+1) (by omega) x,rfl⟩

-- A nonzero integrated connecting class detects failure to be the
-- difference of two local cohomology classes, for actual native bundles.
example (U V : Opens M) (p q : ℕ) (h : n=p+q+1)
    (x : NativeOpenFlat.Cohomology c hc A (U ⊓ V) p)
    (hx : cohomologyMap c hc A O K (U ⊔ V) (p+1) q (by omega)
      (NativeOpenFlat.connectingOnQuotients c hc A U V p x) ≠ 0) :
    x ∉ (NativeOpenFlat.differenceOnQuotients c hc A U V p).range := by
  intro hlocal
  have hz : NativeOpenFlat.connectingOnQuotients c hc A U V p x=0 := by
    change x ∈ (NativeOpenFlat.connectingOnQuotients c hc A U V p).ker
    rw [← NativeOpenFlat.exact_quotients_at_intersection]
    exact hlocal
  apply hx
  rw [hz,map_zero]
