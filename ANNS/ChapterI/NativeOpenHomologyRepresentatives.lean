module

public import ANNS.ChapterI.NonnegativeCohomologyRepresentatives
public import ANNS.ChapterI.ContinuousDualHomologyRepresentatives
public import ANNS.ChapterI.NativeOpenFlatCohomology
public import ANNS.ChapterI.NativeOpenFlatConnecting
public import ANNS.ChapterI.NativeOpenGeometricCurrents
public import ANNS.ChapterI.NativeOpenCurrentConnecting

/-! # Native ordinary and current representatives agree with explicit quotients

These formulas use the previously constructed native complexes and the
same representative forms and LF currents, including both degree-zero
endpoints. They add no compatibility premise.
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

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))


local instance ordinaryRepresentativeAdd (U : Opens M) : ∀ p,AddCommGroup (Open.Space A U p) := fun _ ↦ inferInstance
local instance ordinaryRepresentativeModule (U : Opens M) : ∀ p,Module ℂ (Open.Space A U p) := fun _ ↦ inferInstance

theorem homologyEquiv_homologyClass (U : Opens M) (p : ℕ) (a : cycles c hc A U p) :
    homologyEquiv c hc A U p (homologyClass c hc A U p a)=
      NonnegativeCohomology.classOf (d c hc A U) (d_square c hc A U) p a :=
  NonnegativeCohomology.homologyEquiv_homologyClass (d c hc A U) (d_square c hc A U) p a

theorem homologyClass_surjective (U : Opens M) (p : ℕ) :
    Function.Surjective (homologyClass c hc A U p) :=
  NonnegativeCohomology.homologyClass_surjective (d c hc A U) (d_square c hc A U) p

end ANNS.NativeOpenFlat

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

local instance representativeNativeInst1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance representativeNativeInst2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance representativeNativeInst3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance representativeNativeInst4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance representativeNativeInst5 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance representativeNativeInst6 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance representativeNativeInst7 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance representativeNativeInst8 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance representativeNativeInst9 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance


theorem homologyEquiv_homologyClass (U : Opens M) (p : ℕ) (a : cycles A Γ U p) :
    homologyEquiv A Γ hΓ U p (homologyClass A Γ hΓ U p a)=
      ContinuousDualComplex.classOf (openTestD A Γ U) (openTestD_comp A Γ hΓ U) p a :=
  ContinuousDualComplex.homologyEquiv_homologyClass (openTestD A Γ U) (openTestD_comp A Γ hΓ U) p a

theorem homologyClass_surjective (U : Opens M) (p : ℕ) :
    Function.Surjective (homologyClass A Γ hΓ U p) :=
  ContinuousDualComplex.homologyClass_surjective (openTestD A Γ U) (openTestD_comp A Γ hΓ U) p

end ANNS.NativeOpenCurrents
