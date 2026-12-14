module

public import ANNS.ChapterI.NativeOpenGeometricCurrents
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Open-top currents coincide with the existing global LF-current quotient

The comparison is induced by the actual continuous identity on compactly
supported sections, between the all-compact-support LF topology and the
exhaustion topology. It commutes with the genuine connection and descends
in every test degree, including zero and the integer geometric reindexing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenCurrents
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

local instance globalInst1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance globalInst2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance globalInst3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance globalInst4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

variable (K : CompactExhaustion M)

local instance globalInst5 : ∀ p,AddCommGroup (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance globalInst6 : ∀ p,Module ℂ (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance globalInst7 : ∀ p,TopologicalSpace (OpenTests A (⊤ : Opens M) p) := fun _ ↦ inferInstance
local instance globalInst8 : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance globalInst9 : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance globalInst10 : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance

def globalToTopCohomologyEquiv (p : ℕ) : FlatBundleCurrents.Cohomology A Γ hΓ K p ≃ₗ[ℂ]
    Cohomology A Γ hΓ ⊤ p :=
  ContinuousDualComplex.cohomologyEquiv (openTestD A Γ ⊤) (FlatBundleCurrents.testDifferential A Γ K)
    (openTestD_comp A Γ hΓ ⊤) (FlatBundleCurrents.testDifferential_square A Γ hΓ K)
    (fun p ↦ ((A.formCover (Fin p)).openTopEquiv K).toContinuousLinearMap)
    (fun p f ↦ (openTestD_top A Γ K p f).symm)
    (fun p ↦ ((A.formCover (Fin p)).openTopEquiv K).symm.toContinuousLinearMap)
    (fun _ _ ↦ rfl)
    (fun p f ↦ ((A.formCover (Fin p)).openTopEquiv K).apply_symm_apply f)
    (fun p f ↦ ((A.formCover (Fin p)).openTopEquiv K).symm_apply_apply f) p

def topCohomologyEquiv (p : ℕ) : Cohomology A Γ hΓ ⊤ p ≃ₗ[ℂ]
    FlatBundleCurrents.Cohomology A Γ hΓ K p := (globalToTopCohomologyEquiv A Γ hΓ K p).symm

def topGeometricEquiv (n p : ℕ) : GeometricCohomology A Γ hΓ ⊤ n ((n : ℤ)-p) ≃ₗ[ℂ]
    FlatBundleCurrents.GeometricCohomology A Γ hΓ K n ((n : ℤ)-p) :=
  (geometricUnsignedEquiv A Γ hΓ ⊤ n p).trans ((topCohomologyEquiv A Γ hΓ K p).trans
    (FlatBundleCurrents.geometricUnsignedEquiv A Γ hΓ K n p).symm)

end ANNS.NativeOpenCurrents
