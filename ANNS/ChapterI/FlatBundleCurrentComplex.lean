module

public import ANNS.ChapterI.BundleFlatComplex
public import ANNS.ChapterI.GeometricCurrentSigns

/-! # LF-current cohomology for an actual flat vector bundle

Parallel local frames make the constructed exterior covariant derivative
square zero. Its LF-continuous transpose defines the actual kernel/range
quotient, also with the geometric current sign. Exhaustion independence is
proved by the identity on the underlying compactly supported sections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.FlatBundleCurrents
open BundleConnection ContinuousDualComplex CurrentSigns

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

local instance instFlatBundleCurrentModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatBundleCurrentModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatBundleCurrentModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatBundleCurrentFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

abbrev Tests (K : CompactExhaustion M) (p : ℕ) := (A.formCover (Fin p)).TestSpace K

variable (Γ : Atlas A) (hΓ : ParallelFrames A Γ) (K : CompactExhaustion M)

local instance instFlatBundleCurrentAdd : ∀ p,AddCommGroup (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatBundleCurrentModule : ∀ p,Module ℂ (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatBundleCurrentTopology : ∀ p,TopologicalSpace (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatBundleCurrentContinuousSMul : ∀ p,ContinuousSMul ℂ (Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance instFlatBundleCurrentConstSMul : ∀ p,ContinuousConstSMul ℂ (Tests A K p) := fun _ ↦ inferInstance

def testDifferential (p : ℕ) : Tests A K p →L[ℂ] Tests A K (p+1) := testDCLM A Γ K

include hΓ in
theorem testDifferential_square (p : ℕ) :
    (testDifferential A Γ K (p+1)).comp (testDifferential A Γ K p)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  apply Subtype.ext
  exact smoothD_square_parallel A Γ hΓ η.val

abbrev Current (p : ℕ) := StrongDual ℂ (Tests A K p)

abbrev differential (p : ℕ) := ContinuousDualComplex.differential (testDifferential A Γ K) p

abbrev cycles (p : ℕ) := ContinuousDualComplex.cycles (testDifferential A Γ K) p

abbrev Cohomology (p : ℕ) := ContinuousDualComplex.Cohomology (testDifferential A Γ K)
  (testDifferential_square A Γ hΓ K) p

def classOf (p : ℕ) : cycles A Γ K p →ₗ[ℂ] Cohomology A Γ hΓ K p :=
  ContinuousDualComplex.classOf _ _ p

theorem classOf_zero_iff (p : ℕ) (T : cycles A Γ K p) :
    classOf A Γ hΓ K p T=0 ↔ ∃ S : Current A K (p+1),differential A Γ K p S=T.val :=
  ContinuousDualComplex.classOf_zero_iff _ _ p T

abbrev signedTest (n p : ℕ) := scaledTest (testDifferential A Γ K) (sign n) p

abbrev SignedCohomology (n p : ℕ) := ContinuousDualComplex.Cohomology (signedTest A Γ K n)
  (scaledTest_square _ (testDifferential_square A Γ hΓ K) (sign n)) p

def signedEquiv (n p : ℕ) : SignedCohomology A Γ hΓ K n p ≃ₗ[ℂ] Cohomology A Γ hΓ K p :=
  scaledCohomologyEquiv _ (testDifferential_square A Γ hΓ K) (sign n) (sign_ne_zero n) p

theorem signedDifferential_eq_currentD (n p q : ℕ) (h : n=p+q+1)
    (T : Current A K (p+1)) :
    ContinuousDualComplex.differential (signedTest A Γ K n) p T=BundleConnection.currentD A Γ K q T := by
  rw [scaled_differential,sign_of_degree n p q h]
  rfl

def changeExhaustion (L : CompactExhaustion M) (p : ℕ) :
    Cohomology A Γ hΓ K p ≃ₗ[ℂ] Cohomology A Γ hΓ L p :=
  (ContinuousDualComplex.cohomologyEquiv (testDifferential A Γ K) (testDifferential A Γ L)
    (testDifferential_square A Γ hΓ K) (testDifferential_square A Γ hΓ L)
    (fun p ↦ ((A.formCover (Fin p)).changeExhaustion K L).toContinuousLinearMap)
    (fun _ η ↦ testD_changeExhaustion A Γ K L η)
    (fun p ↦ ((A.formCover (Fin p)).changeExhaustion L K).toContinuousLinearMap)
    (fun _ η ↦ testD_changeExhaustion A Γ L K η)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p).symm

end ANNS.FlatBundleCurrents
