module

public import ANNS.ChapterII.LocalDRLFChange

/-! # ANNS II.3.65, II.3.73. The signed transpose compares the two models on the top open. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open Bundle
open scoped ContDiff Manifold

namespace DualComplex
open BundleConnection NativeGeometricCurrents FlatBundleCurrents

variable {E : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ) (n : ℕ)
local instance lfTop1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance lfTop2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance lfTop3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance lfTop4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance lfTop5 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance lfTop6 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance lfTop7 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance lfTop8 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance lfTop9 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance lfTop10 : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance lfTop11 : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance lfTop12 : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance lfTop13 : ∀ p,ContinuousConstSMul ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance


variable (K : CompactExhaustion M)

local instance lfTop14 : ∀ p, AddCommGroup (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance lfTop15 : ∀ p, Module ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance lfTop16 : ∀ p, TopologicalSpace (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance lfTop17 : ∀ p, ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance lfTop18 : ∀ p, ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance


open ContinuousDualComplex


variable (L : CompactExhaustion M)

theorem changeMap_top_signed (hn : Module.finrank ℝ E = n) (p q : ℕ) (h : (n : ℤ)-p=q)
    (x : NativeOpenCurrents.Cohomology A Γ hΓ ⊤ p) :
    (HomologicalComplex.homologyMap (changeMap A Γ hΓ n K L) q).hom
      ((integerUnsignedEquivAt (testDifferential A Γ K) (testDifferential_square A Γ hΓ K)
        n p q h).symm (NativeOpenCurrents.topCohomologyEquiv A Γ hΓ K p x)) =
    (integerUnsignedEquivAt (testDifferential A Γ L) (testDifferential_square A Γ hΓ L)
      n p q h).symm (NativeOpenCurrents.topCohomologyEquiv A Γ hΓ L p x) := by
  apply (LinearEquiv.eq_symm_apply _).mpr
  refine (changeMap_unsigned A Γ hΓ n K L hn p q h _).trans ?_
  rw [LinearEquiv.apply_symm_apply,changeMap_top]

end DualComplex

end ANNS.ChapterII.LocalDeRham
