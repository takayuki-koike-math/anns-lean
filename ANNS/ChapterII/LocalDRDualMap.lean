module

public import ANNS.ChapterII.LocalDRCutoff
public import ANNS.ChapterII.LocalDRCompactTransport
public import ANNS.ChapterI.NativeGeometricCechRows
public import ANNS.ChapterI.FlatBundleGeometricCurrents

/-! # ANNS II.3.65, II.3.73. The restriction of compact currents is a signed cochain map. -/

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
local instance (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,ContinuousConstSMul ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance

def restrictMap : compactGeometricComplex A Γ hΓ n ⟶ NativeGeometricCurrents.complex A Γ hΓ n ⊤ :=
  ContinuousDualComplex.integerMap (openTestD A Γ ⊤)
    (fun p ↦ smoothDCLM (p := p) A Γ) (openTestD_comp A Γ hΓ ⊤)
    (smoothDCLM_square_parallel A Γ hΓ) (fun p ↦ (A.formCover (Fin p)).openTestForget ⊤)
    (fun _ _ ↦ rfl) n

def toDual (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q) :
    (compactGeometricComplex A Γ hΓ n).X q ≃ₗ[ℂ] StrongDual ℂ (BundleConnection.Forms A p) :=
  ContinuousDualComplex.integerObjectEquivAt (fun p ↦ smoothDCLM (p := p) A Γ)
    (smoothDCLM_square_parallel A Γ hΓ) n p q h

theorem restrictMap_object (p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q)
    (T : (compactGeometricComplex A Γ hΓ n).X q) :
    objectEquiv A Γ hΓ n ⊤ p q h ((restrictMap A Γ hΓ n).f q T) =
      OpenCurrents.restrictTests (A.formCover (Fin p)) (toDual A Γ hΓ n p q h T) :=
  ContinuousDualComplex.integerMap_object (openTestD A Γ ⊤)
    (fun p ↦ smoothDCLM (p := p) A Γ) (openTestD_comp A Γ hΓ ⊤)
    (smoothDCLM_square_parallel A Γ hΓ) (fun p ↦ (A.formCover (Fin p)).openTestForget ⊤)
    (fun _ _ ↦ rfl) n p q h T

omit [T2Space M] in
theorem above (q : ℕ) (h : n < q) : Subsingleton ((compactGeometricComplex A Γ hΓ n).X q) :=
  ContinuousDualComplex.integerObject_above _ _ n q (by exact_mod_cast h)

omit [T2Space M] in
theorem below (h : Module.finrank ℝ E = n) :
    Subsingleton ((compactGeometricComplex A Γ hΓ n).X (-1)) := by
  subst n
  exact ContinuousDualComplex.integerObject_below _ _ _ (FormDegreeBounds.bundleForms_subsingleton A)
    (-1) (by norm_num)

end DualComplex

end ANNS.ChapterII.LocalDeRham
