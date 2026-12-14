module

public import ANNS.ChapterI.NativeOpenCurrentComplex
public import ANNS.ChapterI.FlatBundleGeometricCurrents
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Actual open flat-current quotients in geometric integer degree

The open LF test topology and the actual connection feed the existing
signed integer complex. Both dimension endpoints vanish as expected.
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

local instance geometricInst1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance geometricInst2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance geometricInst3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance geometricInst4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance geometricInst5 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance geometricInst6 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance geometricInst7 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance geometricInst8 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance geometricInst9 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

abbrev Cohomology (U : Opens M) (p : ℕ) := ContinuousDualComplex.Cohomology
  (openTestD A Γ U) (openTestD_comp A Γ hΓ U) p

def homologyEquiv (U : Opens M) (p : ℕ) :
    (complex A Γ hΓ U).homology p ≃ₗ[ℂ] Cohomology A Γ hΓ U p :=
  ContinuousDualComplex.homologyEquiv (openTestD A Γ U) (openTestD_comp A Γ hΓ U) p

def geometricComplex (U : Opens M) (n : ℕ) := ContinuousDualComplex.integerComplex
  (openTestD A Γ U) (openTestD_comp A Γ hΓ U) n

abbrev GeometricCohomology (U : Opens M) (n : ℕ) (q : ℤ) := (geometricComplex A Γ hΓ U n).homology q

def geometricUnsignedEquiv (U : Opens M) (n p : ℕ) :
    GeometricCohomology A Γ hΓ U n ((n : ℤ)-p) ≃ₗ[ℂ] Cohomology A Γ hΓ U p :=
  ContinuousDualComplex.integerUnsignedEquiv _ _ n p

def geometricUnsignedEquivAt (U : Opens M) (n p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q) :
    GeometricCohomology A Γ hΓ U n q ≃ₗ[ℂ] Cohomology A Γ hΓ U p :=
  ContinuousDualComplex.integerUnsignedEquivAt _ _ n p q h

theorem geometric_above (U : Opens M) (n : ℕ) (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton (GeometricCohomology A Γ hΓ U n q) :=
  ContinuousDualComplex.integerHomology_above _ _ n q hq

omit Γ hΓ [T2Space M] [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem openTests_subsingleton (U : Opens M) (p : ℕ) (hp : Module.finrank ℝ E<p) :
    Subsingleton (OpenTests A U p) := by
  let := FormDegreeBounds.bundleForms_subsingleton A p hp
  exact ⟨fun f g ↦ Subtype.ext (Subsingleton.elim _ _)⟩

theorem geometric_below (U : Opens M) (q : ℤ) (hq : q<0) :
    Subsingleton (GeometricCohomology A Γ hΓ U (Module.finrank ℝ E) q) :=
  ContinuousDualComplex.integerHomology_below _ _ _ (openTests_subsingleton A U) q hq

end ANNS.NativeOpenCurrents
