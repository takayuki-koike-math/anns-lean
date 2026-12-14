module

public import ANNS.ChapterI.CurrentQuotientComparison
public import ANNS.ChapterI.FormDegreeBounds
public import ANNS.ChapterI.BundleFlatZeroDuality

/-! # Integer-degree currents and compact currents on native flat bundles

Both LF tests and all smooth forms use the actual constructed connection.
The common signed integer complex handles both endpoints. The established
Frechet duality is identified with its homology, including zero test degree.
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

local instance instFlatBundleGeometric1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatBundleGeometric2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatBundleGeometric3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFlatBundleGeometric4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance instFlatBundleGeometric5 (p : ℕ) : IsUniformAddGroup (Forms A p) := (A.formCover (Fin p)).compatible_uniformAddGroup
local instance instFlatBundleGeometric6 (p : ℕ) : CompleteSpace (Forms A p) := (A.formCover (Fin p)).compatible_complete
local instance instFlatBundleGeometric7 (p : ℕ) : FirstCountableTopology (Forms A p) := (A.formCover (Fin p)).compatible_firstCountable
local instance instFlatBundleGeometric8 (p : ℕ) : ContinuousSMul ℝ (Forms A p) := (A.formCover (Fin p)).compatible_continuousSMul_real
local instance instFlatBundleGeometric9 (p : ℕ) : PolynormableSpace ℂ (Forms A p) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace
local instance instFlatBundleGeometricAdd : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance instFlatBundleGeometricModule : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance instFlatBundleGeometricTopology : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance
local instance instFlatBundleGeometricConstSMul : ∀ p,ContinuousConstSMul ℂ (Forms A p) := fun _ ↦ inferInstance
local instance instFlatBundleGeometricTopAdd : ∀ p,IsTopologicalAddGroup (Forms A p) := fun _ ↦ inferInstance

def compactGeometricComplex (n : ℕ) := ContinuousDualComplex.integerComplex
  (fun p ↦ smoothDCLM (p := p) A Γ) (smoothDCLM_square_parallel A Γ hΓ) n

abbrev CompactGeometricCohomology (n : ℕ) (q : ℤ) := (compactGeometricComplex A Γ hΓ n).homology q

def compactPositiveComparison (n p q : ℕ) :
    CompactGeometricCohomology A Γ hΓ n ((n : ℤ)-(p+1 : ℕ)) ≃ₗ[ℂ]
      CompactCurrentCohomology A Γ hΓ p q :=
  (ContinuousDualComplex.integerUnsignedEquiv _ _ n (p+1)).trans
    (ContinuousDualComplex.successorSignedEquiv _ _ p _ _
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

def compactPositiveDuality (n p : ℕ) [T2Space (PositiveCohomology A Γ hΓ (p+1))] :
    CompactGeometricCohomology A Γ hΓ n ((n : ℤ)-(p+1 : ℕ)) ≃ₗ[ℂ]
      StrongDual ℂ (PositiveCohomology A Γ hΓ p) :=
  (compactPositiveComparison A Γ hΓ n p 0).trans (compactCurrentDualityEquiv A Γ hΓ p 0)

def compactFinitePositiveDuality (n p : ℕ)
    [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ p)]
    [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ (p+1))] :
    CompactGeometricCohomology A Γ hΓ n ((n : ℤ)-(p+1 : ℕ)) ≃ₗ[ℂ]
      Module.Dual ℂ (PositiveCohomology A Γ hΓ p) :=
  (compactPositiveComparison A Γ hΓ n p 0).trans (finiteCurrentAlgebraicDualEquiv A Γ hΓ p 0)

def compactZeroComparison (n : ℕ) : CompactGeometricCohomology A Γ hΓ n n ≃ₗ[ℂ]
    TopologicalCohomology.ZeroDualCohomology (smoothDCLM (p := 0) A Γ) 1 :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n 0 n (sub_zero _)).trans
    (ContinuousDualComplex.zeroEquiv _ _)

def compactZeroDuality (n : ℕ) [T2Space (PositiveCohomology A Γ hΓ 0)] :
    CompactGeometricCohomology A Γ hΓ n n ≃ₗ[ℂ] StrongDual ℂ (ZeroCohomology A Γ) :=
  (compactZeroComparison A Γ hΓ n).trans
    (TopologicalCohomology.zeroDualityEquiv _ (smoothDCLM (p := 1) A Γ)
      (smoothDCLM_square_parallel A Γ hΓ 0) 1 one_ne_zero)

def compactFiniteZeroDuality (n : ℕ)
    [FiniteDimensional ℂ (ZeroCohomology A Γ)] [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ 0)] :
    CompactGeometricCohomology A Γ hΓ n n ≃ₗ[ℂ] Module.Dual ℂ (ZeroCohomology A Γ) :=
  (compactZeroComparison A Γ hΓ n).trans
    (TopologicalCohomology.finiteZeroAlgebraicDualEquiv _ (smoothDCLM (p := 1) A Γ)
      (smoothDCLM_square_parallel A Γ hΓ 0) 1 one_ne_zero)

theorem compactGeometric_above (n : ℕ) (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton (CompactGeometricCohomology A Γ hΓ n q) :=
  ContinuousDualComplex.integerHomology_above _ _ n q hq

theorem compactGeometric_below (q : ℤ) (hq : q<0) :
    Subsingleton (CompactGeometricCohomology A Γ hΓ (Module.finrank ℝ E) q) :=
  ContinuousDualComplex.integerHomology_below _ _ _ (FormDegreeBounds.bundleForms_subsingleton A) q hq

variable [T2Space M] (K : CompactExhaustion M)

local instance instFlatBundleGeometricTestAdd : ∀ p,AddCommGroup (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatBundleGeometricTestModule : ∀ p,Module ℂ (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatBundleGeometricTestTopology : ∀ p,TopologicalSpace (Tests A K p) := fun _ ↦ inferInstance
local instance instFlatBundleGeometricTestSMul : ∀ p,ContinuousSMul ℂ (Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance instFlatBundleGeometricTestConstSMul : ∀ p,ContinuousConstSMul ℂ (Tests A K p) := fun _ ↦ inferInstance

def geometricComplex (n : ℕ) := ContinuousDualComplex.integerComplex
  (testDifferential A Γ K) (testDifferential_square A Γ hΓ K) n

abbrev GeometricCohomology (n : ℕ) (q : ℤ) := (geometricComplex A Γ hΓ K n).homology q

def geometricUnsignedEquiv (n p : ℕ) :
    GeometricCohomology A Γ hΓ K n ((n : ℤ)-p) ≃ₗ[ℂ] Cohomology A Γ hΓ K p :=
  ContinuousDualComplex.integerUnsignedEquiv _ _ n p

theorem geometric_above (n : ℕ) (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton (GeometricCohomology A Γ hΓ K n q) :=
  ContinuousDualComplex.integerHomology_above _ _ n q hq

theorem geometric_below (q : ℤ) (hq : q<0) :
    Subsingleton (GeometricCohomology A Γ hΓ K (Module.finrank ℝ E) q) :=
  ContinuousDualComplex.integerHomology_below _ _ _ (FormDegreeBounds.bundleTests_subsingleton A K) q hq

end ANNS.FlatBundleCurrents
