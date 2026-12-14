module

public import ANNS.ChapterI.FlatBundleGeometricCurrents
public import ANNS.ChapterI.BundleCompactTestEquiv
public import ANNS.ChapterI.FormDegreeBounds
public import ANNS.ChapterI.BundleFlatZeroDuality

/-! # Compact-base comparison of actual currents and compact currents

On a compact manifold the genuine LF test topology equals the Frechet
topology of all smooth forms. Transposing that proved continuous identity
identifies both current complexes, their actual quotients and the signed
integer-degree geometric cohomologies. The representative current is unchanged.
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
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

local instance compactBaseCurrent1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactBaseCurrent2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactBaseCurrent3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactBaseCurrent4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance compactBaseCurrent5 (p : ℕ) : IsUniformAddGroup (Forms A p) := (A.formCover (Fin p)).compatible_uniformAddGroup
local instance compactBaseCurrent6 (p : ℕ) : CompleteSpace (Forms A p) := (A.formCover (Fin p)).compatible_complete
local instance compactBaseCurrent7 (p : ℕ) : FirstCountableTopology (Forms A p) := (A.formCover (Fin p)).compatible_firstCountable
local instance compactBaseCurrent8 (p : ℕ) : ContinuousSMul ℝ (Forms A p) := (A.formCover (Fin p)).compatible_continuousSMul_real
local instance compactBaseCurrent9 (p : ℕ) : PolynormableSpace ℂ (Forms A p) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace
local instance compactBaseCurrentAdd : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance compactBaseCurrentModule : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance compactBaseCurrentTopology : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance
local instance compactBaseCurrentConstSMul : ∀ p,ContinuousConstSMul ℂ (Forms A p) := fun _ ↦ inferInstance
local instance compactBaseCurrentTopAdd : ∀ p,IsTopologicalAddGroup (Forms A p) := fun _ ↦ inferInstance


variable [T2Space M] [CompactSpace M] (K : CompactExhaustion M)

local instance compactBaseTestAdd : ∀ p,AddCommGroup (Tests A K p) := fun _ ↦ inferInstance
local instance compactBaseTestModule : ∀ p,Module ℂ (Tests A K p) := fun _ ↦ inferInstance
local instance compactBaseTestTopology : ∀ p,TopologicalSpace (Tests A K p) := fun _ ↦ inferInstance
local instance compactBaseTestSMul : ∀ p,ContinuousSMul ℂ (Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance compactBaseTestConstSMul : ∀ p,ContinuousConstSMul ℂ (Tests A K p) := fun _ ↦ inferInstance

def compactBaseTestEquiv (p : ℕ) : Tests A K p ≃L[ℂ] Forms A p :=
  (A.formCover (Fin p)).testSpaceOnCompactEquiv K

theorem compactBaseTestEquiv_d (p : ℕ) (f : Tests A K p) :
    smoothDCLM (p := p) A Γ (compactBaseTestEquiv A K p f)=
      compactBaseTestEquiv A K (p+1) (testDifferential A Γ K p f) := rfl

theorem compactBaseTestEquiv_symm_d (p : ℕ) (f : Forms A p) :
    testDifferential A Γ K p ((compactBaseTestEquiv A K p).symm f)=
      (compactBaseTestEquiv A K (p+1)).symm (smoothDCLM (p := p) A Γ f) := rfl

def compactBaseCurrentEquiv (p : ℕ) : StrongDual ℂ (Forms A p) ≃L[ℂ] Current A K p where
  toFun := Distribution.extend (compactBaseTestEquiv A K p).toContinuousLinearMap
  invFun := Distribution.extend (compactBaseTestEquiv A K p).symm.toContinuousLinearMap
  left_inv T := by
    apply ContinuousLinearMap.ext
    intro f
    change T (compactBaseTestEquiv A K p ((compactBaseTestEquiv A K p).symm f))=T f
    rw [ContinuousLinearEquiv.apply_symm_apply]
  right_inv T := by
    apply ContinuousLinearMap.ext
    intro f
    change T ((compactBaseTestEquiv A K p).symm (compactBaseTestEquiv A K p f))=T f
    rw [ContinuousLinearEquiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (Distribution.extend (compactBaseTestEquiv A K p).toContinuousLinearMap).continuous
  continuous_invFun := (Distribution.extend (compactBaseTestEquiv A K p).symm.toContinuousLinearMap).continuous

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] [T2Space M] in
theorem compactBaseCurrentEquiv_apply (p : ℕ) (T : StrongDual ℂ (Forms A p)) (f : Tests A K p) :
    compactBaseCurrentEquiv A K p T f=T f.val := rfl

def compactBaseCohomologyEquiv (p : ℕ) :
    ContinuousDualComplex.Cohomology (fun p ↦ smoothDCLM (p := p) A Γ)
      (smoothDCLM_square_parallel A Γ hΓ) p ≃ₗ[ℂ] Cohomology A Γ hΓ K p :=
  ContinuousDualComplex.cohomologyEquiv (testDifferential A Γ K)
    (fun p ↦ smoothDCLM (p := p) A Γ) (testDifferential_square A Γ hΓ K)
    (smoothDCLM_square_parallel A Γ hΓ)
    (fun p ↦ (compactBaseTestEquiv A K p).toContinuousLinearMap)
    (compactBaseTestEquiv_d A Γ K)
    (fun p ↦ (compactBaseTestEquiv A K p).symm.toContinuousLinearMap)
    (compactBaseTestEquiv_symm_d A Γ K)
    (fun p ↦ (compactBaseTestEquiv A K p).apply_symm_apply)
    (fun p ↦ (compactBaseTestEquiv A K p).symm_apply_apply) p

def compactBaseGeometricEquiv (n p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q) :
    CompactGeometricCohomology A Γ hΓ n q ≃ₗ[ℂ] GeometricCohomology A Γ hΓ K n q :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n p q h).trans
    ((compactBaseCohomologyEquiv A Γ hΓ K p).trans
      (ContinuousDualComplex.integerUnsignedEquivAt _ _ n p q h).symm)

end ANNS.FlatBundleCurrents
