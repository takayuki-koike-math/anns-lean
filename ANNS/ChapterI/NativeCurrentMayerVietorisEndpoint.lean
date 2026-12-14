module

public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients
public import ANNS.ChapterI.NativeSignedPairCohomology
public import ANNS.ChapterI.CompactMayerVietorisQuotients

/-! # I.8.53: the actual top-current Mayer-Vietoris endpoint

Above the manifold dimension, actual LF tests and their current cohomology
vanish. Exactness then proves injectivity of the top-current restriction.
This supplies the endpoint needed for the degree-zero integration comparison.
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

namespace ANNS.NativeOpenSignedCurrents
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ) (n : ℕ)

local instance signedQuotientEndpointModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientEndpointModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientEndpointModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientEndpointFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


local instance signedQuotientEndpointAdd (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientEndpointModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientEndpointTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientEndpointSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance signedQuotientEndpointConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

variable (U V : Opens M)

local instance signedQuotientEndpointCyclesAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A Γ W) p) :=
  (ContinuousDualComplex.cycles (openTestD A Γ W) p).addCommGroup
local instance signedQuotientEndpointCyclesModule (W : Opens M) (p : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A Γ W) p) :=
  (ContinuousDualComplex.cycles (openTestD A Γ W) p).module

variable [SigmaCompactSpace M]

local instance signedQuotientEndpointHomologyGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A Γ hΓ W p) := Submodule.Quotient.addCommGroup _
local instance signedQuotientEndpointHomologyModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A Γ hΓ W p) := Submodule.Quotient.module _
local instance signedQuotientEndpointPairGroup (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  inferInstance
local instance signedQuotientEndpointPairMonoid (p : ℕ) :
    AddCommMonoid (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  (signedQuotientEndpointPairGroup A Γ hΓ U V p).toAddCommMonoid
local instance signedQuotientEndpointPairModule (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  inferInstance


omit [SigmaCompactSpace M] in
theorem currentCohomology_above_dimension (W : Opens M) (p : ℕ) (hp : Module.finrank ℝ E<p) :
    Subsingleton (NativeOpenCurrents.Cohomology A Γ hΓ W p) := by
  let : Subsingleton (OpenTests A W p) := NativeOpenCurrents.openTests_subsingleton A W p hp
  exact ContinuousDualComplex.quotient_subsingleton (openTestD A Γ W) (openTestD_comp A Γ hΓ W) p

theorem restrictionOnQuotients_injective (p : ℕ) (hp : Module.finrank ℝ E≤p) :
    Function.Injective (restrictionOnQuotients A Γ hΓ n U V p) := by
  apply LinearMap.ker_eq_bot.mp
  rw [← exact_quotients_at_union A Γ hΓ n U V p]
  apply le_antisymm _ bot_le
  rintro _ ⟨x,rfl⟩
  let : Subsingleton (NativeOpenCurrents.Cohomology A Γ hΓ (U ⊓ V) (p+1)) :=
    currentCohomology_above_dimension A Γ hΓ (U ⊓ V) (p+1) (by omega)
  change connectingOnQuotients A Γ hΓ n U V p x=0
  rw [Subsingleton.elim x 0,map_zero]

end ANNS.NativeOpenSignedCurrents
