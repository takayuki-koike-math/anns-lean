module

public import ANNS.ChapterII.LocalDRTestFactor

/-! # ANNS II.3.65, II.3.73. Change exhaustion by transposing the identity on test forms, with the geometric signs. -/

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
local instance lfChange1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance lfChange2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance lfChange3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance lfChange4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance lfChange5 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance lfChange6 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance lfChange7 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance lfChange8 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance lfChange9 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance lfChange10 : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance lfChange11 : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance lfChange12 : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance lfChange13 : ∀ p,ContinuousConstSMul ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance


variable (K : CompactExhaustion M)

local instance lfChange14 : ∀ p, AddCommGroup (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance lfChange15 : ∀ p, Module ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance lfChange16 : ∀ p, TopologicalSpace (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance lfChange17 : ∀ p, ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance lfChange18 : ∀ p, ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance


open ContinuousDualComplex


variable (L : CompactExhaustion M)

def changeMap : geometricComplex A Γ hΓ K n ⟶ geometricComplex A Γ hΓ L n :=
  integerMap (testDifferential A Γ L) (testDifferential A Γ K)
    (testDifferential_square A Γ hΓ L) (testDifferential_square A Γ hΓ K)
    (fun p ↦ ((A.formCover (Fin p)).changeExhaustion L K).toContinuousLinearMap)
    (fun _ η ↦ testD_changeExhaustion A Γ L K η) n

theorem changeMap_apply (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q)
    (T : (geometricComplex A Γ hΓ K n).X q) (η : FlatBundleCurrents.Tests A L p) :
    integerObjectEquivAt (testDifferential A Γ L) (testDifferential_square A Γ hΓ L) n p q h
        ((changeMap A Γ hΓ n K L).f q T) η =
      integerObjectEquivAt (testDifferential A Γ K) (testDifferential_square A Γ hΓ K) n p q h T
        ((A.formCover (Fin p)).changeExhaustion L K η) :=
  congrArg (fun z ↦ z η) (integerMap_object (testDifferential A Γ L) (testDifferential A Γ K)
    (testDifferential_square A Γ hΓ L) (testDifferential_square A Γ hΓ K)
    (fun p ↦ ((A.formCover (Fin p)).changeExhaustion L K).toContinuousLinearMap)
    (fun _ ζ ↦ testD_changeExhaustion A Γ L K ζ) n p q h T)

theorem changeMap_top (p : ℕ) (x : NativeOpenCurrents.Cohomology A Γ hΓ ⊤ p) :
    FlatBundleCurrents.changeExhaustion A Γ hΓ K L p
      (NativeOpenCurrents.topCohomologyEquiv A Γ hΓ K p x) =
    NativeOpenCurrents.topCohomologyEquiv A Γ hΓ L p x := by
  obtain ⟨z,rfl⟩ := classOf_surjective _ _ _ x
  rfl

theorem changeMap_unsigned (hn : Module.finrank ℝ E = n) (p q : ℕ) (h : (n : ℤ)-p=q)
    (x : GeometricCohomology A Γ hΓ K n q) :
    integerUnsignedEquivAt (testDifferential A Γ L) (testDifferential_square A Γ hΓ L) n p q h
      ((HomologicalComplex.homologyMap (changeMap A Γ hΓ n K L) q).hom x) =
    FlatBundleCurrents.changeExhaustion A Γ hΓ K L p
      (integerUnsignedEquivAt (testDifferential A Γ K) (testDifferential_square A Γ hΓ K)
        n p q h x) := by
  have ht : Subsingleton ((geometricComplex A Γ hΓ K n).X (-1)) :=
    integerObject_below _ _ n (fun i hi ↦
      FormDegreeBounds.bundleTests_subsingleton A K i (by rw [hn]; exact hi)) (-1) (by norm_num)
  obtain ⟨z,rfl⟩ := IntegerCochain.homologyClass_surjective (geometricComplex A Γ hΓ K n) q x
  exact Transpose.unsigned_map (testDifferential A Γ L) (testDifferential A Γ K)
    (testDifferential_square A Γ hΓ L) (testDifferential_square A Γ hΓ K)
    (fun p ↦ ((A.formCover (Fin p)).changeExhaustion L K).toContinuousLinearMap)
    (fun _ η ↦ testD_changeExhaustion A Γ L K η) n p q h z

end DualComplex

end ANNS.ChapterII.LocalDeRham
