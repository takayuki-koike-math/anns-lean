module

public import ANNS.ChapterI.ContinuousDualComplexEvaluation
public import ANNS.ChapterI.NativeOpenCompactMayerVietoris
public import ANNS.ChapterI.NativeOpenCurrentRestriction
public import ANNS.ChapterI.NativeOpenGeometricCurrents
public import ANNS.ChapterI.FlatBundleGeometricCurrents
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Actual LF-current evaluation against compact-support cohomology

Both quotient variables and the restriction/extension-by-zero square are
constructed from their original native spaces. No finite-dimensionality,
duality or closed-range assertion is an input.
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

local instance nativeCurrentEvaluationInst1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCurrentEvaluationInst2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCurrentEvaluationInst3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeCurrentEvaluationInst4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance nativeCurrentEvaluationInst5 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance nativeCurrentEvaluationInst6 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance nativeCurrentEvaluationInst7 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance nativeCurrentEvaluationInst8 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance nativeCurrentEvaluationInst9 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance


def testCohomologyInclusion (U V : Opens M) (h : U ≤ V) (q : ℕ) :
    NativeOpenCompact.Cohomology A Γ hΓ U q →ₗ[ℂ]
      NativeOpenCompact.Cohomology A Γ hΓ V q :=
  NonnegativeCohomology.cohomologyMap (NativeOpenCompact.d A Γ U)
    (NativeOpenCompact.d_square A Γ hΓ U) (NativeOpenCompact.d A Γ V)
    (NativeOpenCompact.d_square A Γ hΓ V)
    (fun p ↦ ((A.formCover (Fin p)).openInclusion U V h).toLinearMap)
    (fun p η ↦ (openTestD_inclusion A Γ U V h p η).symm) q

theorem testCohomologyInclusion_refl (U : Opens M) (q : ℕ)
    (x : NativeOpenCompact.Cohomology A Γ hΓ U q) :
    testCohomologyInclusion A Γ hΓ U U le_rfl q x=x := by
  refine Quotient.inductionOn x (fun η ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1

theorem testCohomologyInclusion_comp (U V W : Opens M) (hUV : U ≤ V) (hVW : V ≤ W)
    (q : ℕ) (x : NativeOpenCompact.Cohomology A Γ hΓ U q) :
    testCohomologyInclusion A Γ hΓ V W hVW q
      (testCohomologyInclusion A Γ hΓ U V hUV q x)=
        testCohomologyInclusion A Γ hΓ U W (hUV.trans hVW) q x := by
  refine Quotient.inductionOn x (fun η ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1

def evaluation (U : Opens M) (q : ℕ) : Cohomology A Γ hΓ U q →ₗ[ℂ]
    Module.Dual ℂ (NativeOpenCompact.Cohomology A Γ hΓ U q) :=
  ContinuousDualComplex.evaluation (openTestD A Γ U) (openTestD_comp A Γ hΓ U) q

theorem evaluation_classOf (U : Opens M) (q : ℕ)
    (T : ContinuousDualComplex.cycles (openTestD A Γ U) q)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A Γ U) q) :
    evaluation A Γ hΓ U q
      (ContinuousDualComplex.classOf _ (openTestD_comp A Γ hΓ U) q T)
      (NonnegativeCohomology.classOf _ (NativeOpenCompact.d_square A Γ hΓ U) q η)=
        T.val η.val := rfl

theorem evaluation_restriction (U V : Opens M) (h : U ≤ V) (q : ℕ)
    (x : Cohomology A Γ hΓ V q) (y : NativeOpenCompact.Cohomology A Γ hΓ U q) :
    evaluation A Γ hΓ U q (cohomologyRestriction A Γ hΓ U V h q x) y=
      evaluation A Γ hΓ V q x (testCohomologyInclusion A Γ hΓ U V h q y) :=
  ContinuousDualComplex.evaluation_natural (openTestD A Γ U) (openTestD_comp A Γ hΓ U)
    (openTestD A Γ V) (openTestD_comp A Γ hΓ V)
    (fun p ↦ (A.formCover (Fin p)).openInclusion U V h)
    (fun p η ↦ openTestD_inclusion A Γ U V h p η) q x y

end ANNS.NativeOpenCurrents
