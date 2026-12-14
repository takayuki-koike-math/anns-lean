module

public import ANNS.ChapterI.NativeOpenGeometricCurrents
public import ANNS.ChapterI.FlatBundleGeometricCurrents
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Restriction on actual LF-current cohomology -/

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

local instance restrictionInst1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance restrictionInst2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance restrictionInst3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance restrictionInst4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance restrictionInst5 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance restrictionInst6 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance restrictionInst7 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance restrictionInst8 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance restrictionInst9 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance


def cohomologyRestriction (U V : Opens M) (h : U ≤ V) (p : ℕ) :
    Cohomology A Γ hΓ V p →ₗ[ℂ] Cohomology A Γ hΓ U p :=
  ContinuousDualComplex.cohomologyMap (openTestD A Γ U) (openTestD A Γ V)
    (openTestD_comp A Γ hΓ U) (openTestD_comp A Γ hΓ V)
    (fun p ↦ (A.formCover (Fin p)).openInclusion U V h)
    (fun p f ↦ openTestD_inclusion A Γ U V h p f) p

theorem cohomologyRestriction_classOf (U V : Opens M) (h : U ≤ V) (p : ℕ)
    (T : ContinuousDualComplex.cycles (openTestD A Γ V) p) :
    cohomologyRestriction A Γ hΓ U V h p
      (ContinuousDualComplex.classOf _ (openTestD_comp A Γ hΓ V) p T)=
        ContinuousDualComplex.classOf _ (openTestD_comp A Γ hΓ U) p
          (ContinuousDualComplex.transposeCycles (openTestD A Γ U) (openTestD A Γ V)
            (fun p ↦ (A.formCover (Fin p)).openInclusion U V h)
            (fun p f ↦ openTestD_inclusion A Γ U V h p f) p T) := rfl

theorem cohomologyRestriction_refl (U : Opens M) (p : ℕ) (x : Cohomology A Γ hΓ U p) :
    cohomologyRestriction A Γ hΓ U U le_rfl p x=x := by
  refine Quotient.inductionOn x (fun T ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1


theorem cohomologyRestriction_comp (U V W : Opens M) (hUV : U ≤ V) (hVW : V ≤ W)
    (p : ℕ) (x : Cohomology A Γ hΓ W p) :
    cohomologyRestriction A Γ hΓ U V hUV p (cohomologyRestriction A Γ hΓ V W hVW p x)=
      cohomologyRestriction A Γ hΓ U W (hUV.trans hVW) p x := by
  refine Quotient.inductionOn x (fun T ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1


end ANNS.NativeOpenCurrents
