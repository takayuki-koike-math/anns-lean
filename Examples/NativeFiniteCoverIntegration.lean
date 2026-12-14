module

import ANNS.ChapterI.NativeFiniteCoverRepresentatives
import ANNS.ChapterI.NativeCompactIntegration
import ANNS.ChapterI.NativeCompactGoodCoverDimension
import ANNS.ChapterI.FiniteCoverInduction
import ANNS.ChapterI.NativeOpenCubeIntegration
import ANNS.ChapterI.NativeIntegrationGlobalRepresentatives
import ANNS.ChapterI.NativeCurrentMayerVietorisEndpoint
import Mathlib.Algebra.FiveLemma
import ANNS.ChapterI.NativeIntegrationNaturality
import ANNS.ChapterI.NativeFlatQuotientNaturality
import ANNS.ChapterI.NativeSignedQuotientNaturality
import ANNS.ChapterI.NativeSignedHomologyRepresentatives
import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
import ANNS.ChapterI.NativeSignedMayerVietorisQuotients

/-! # Using finite-cover integration without assuming a comparison map

The hypotheses describe actual adapted cube charts on finite intersections.
Neither a cohomology isomorphism nor finite dimensionality is supplied.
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

local instance exampleFiniteCoverDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance exampleFiniteCoverDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance exampleFiniteCoverDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance exampleFiniteCoverDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance exampleFiniteCoverDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance exampleFiniteCoverDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance exampleFiniteCoverDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance exampleFiniteCoverDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance exampleFiniteCoverDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance exampleFiniteCoverDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance exampleFiniteCoverDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance exampleFiniteCoverDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance exampleFiniteCoverDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module


local instance exampleFiniteCoverFlatGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.addCommGroup _
local instance exampleFiniteCoverFlatModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.module _
local instance exampleFiniteCoverCurrentGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.addCommGroup _
local instance exampleFiniteCoverCurrentModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.module _




variable {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)

-- Every actual current class comes from a unique smooth cohomology class.
example (p q : ℕ) (h : p+q=n)
    (T : FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q) :
    ∃! a,globalCohomologyMap c hc A O K p q h a=T := by
  have hb := globalCohomologyMap_finite_cube_cover c hc A O K s U hgood hcover p q h
  obtain ⟨a,ha⟩ := hb.2 T
  exact ⟨a,ha,fun b hb' ↦ hb.1 (hb'.trans ha.symm)⟩

-- The same geometric cover also proves actual finite dimensionality.
include O in
example (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (FlatBundleCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q) :=
  global_current_finite_cube_cover c hc A O K s U hgood hcover p q h

-- On a compact base the same statement holds for compact currents,
-- in the original signed geometric degree.
example [CompactSpace M] (p q : ℕ) (h : p+q=n) :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n p :=
  compactFiniteCubeIntegrationEquiv c hc A O K s U hgood hcover p q h
