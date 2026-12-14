module

public import ANNS.ChapterI.SignedContinuousDualComplex
public import ANNS.ChapterI.CubeCoefficientCohomology
public import ANNS.ChapterI.ChartCurrentCohomology
public import ANNS.ChapterI.TestComplexScalarContinuity

/-! # ANNS current signs without truncated subtraction

At target test degree p in dimension n the transpose sign is (-1)^(n-p),
with an integer exponent. When n=p+q+1 this is exactly ANNS's (-1)^(q+1).
The signed quotient comparison covers p=0 as well as all positive degrees.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.CurrentSigns

def sign (n p : ℕ) : ℂ := (-1 : ℂ)^((n : ℤ)-(p : ℤ))

theorem sign_ne_zero (n p : ℕ) : sign n p ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem sign_of_degree (n p q : ℕ) (h : n=p+q+1) : sign n p=(-1 : ℂ)^(q+1) := by
  unfold sign
  have he : (n : ℤ)-(p : ℤ)=((q+1 : ℕ) : ℤ) := by omega
  rw [he,zpow_natCast]

end ANNS.CurrentSigns

namespace ANNS.EuclideanCurrents
open ExteriorDerivative ContinuousDualComplex CurrentSigns

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E) (n : ℕ)

local instance instGeometricCurrentSignsTestSMul : ∀ p,ContinuousConstSMul ℂ (Tests E F p U) :=
  fun _ ↦ TestComplexScalarContinuity.instContinuousConstSMul U

abbrev signedTest (p : ℕ) := scaledTest (fun p ↦ testD E F p U) (sign n) p

theorem signedTest_square (p : ℕ) :
    (signedTest (F := F) U n (p+1)).comp (signedTest (F := F) U n p)=0 :=
  scaledTest_square _ (fun p ↦ testD_comp_testD E F p U) (sign n) p

abbrev signedDifferential (p : ℕ) := ContinuousDualComplex.differential (signedTest (F := F) U n) p

abbrev SignedCohomology (p : ℕ) := ContinuousDualComplex.Cohomology (signedTest (F := F) U n)
  (signedTest_square (F := F) U n) p

def signedEquiv (p : ℕ) : SignedCohomology (F := F) U n p ≃ₗ[ℂ] Cohomology (F := F) U p :=
  scaledCohomologyEquiv _ (fun p ↦ testD_comp_testD E F p U) (sign n) (sign_ne_zero n) p

theorem signedDifferential_eq_currentD (p q : ℕ) (h : n=p+q+1)
    (T : Current (F := F) U (p+1)) :
    signedDifferential U n p T=currentD E F p q U T := by
  rw [scaled_differential]
  rw [sign_of_degree n p q h]
  rfl

variable [CompleteSpace F]

theorem signedStandardCube_off_top (n p : ℕ) (hp : p ≠ n) :
    Subsingleton (SignedCohomology (F := F) (CompactCube.standardDomain n) n p) := by
  let : Subsingleton (Cohomology (F := F) (CompactCube.standardDomain n) p) :=
    standardCube_off_top n p hp
  exact ⟨fun a b ↦ (signedEquiv (F := F) (CompactCube.standardDomain n) n p).injective (Subsingleton.elim _ _)⟩

def signedStandardCubeTopEquiv (n : ℕ) :
    SignedCohomology (F := F) (CompactCube.standardDomain n) n n ≃ₗ[ℂ] StrongDual ℂ F :=
  (signedEquiv (F := F) (CompactCube.standardDomain n) n n).trans
    (CompactCube.Coefficients.standardCubeTopEquiv F n)

end ANNS.EuclideanCurrents

namespace ANNS.ManifoldCurrents
open ContinuousDualComplex CurrentSigns

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M) (n : ℕ)

local instance instGeometricCurrentSignsAdd : ∀ p,AddCommGroup (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instGeometricCurrentSignsModule : ∀ p,Module ℂ (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instGeometricCurrentSignsTopology : ∀ p,TopologicalSpace (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instGeometricCurrentSignsContinuousSMul : ∀ p,ContinuousSMul ℂ (ManifoldCompactDeRham.Space A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance instGeometricCurrentSignsConstSMul : ∀ p,ContinuousConstSMul ℂ (ManifoldCompactDeRham.Space A K p) :=
  fun _ ↦ inferInstance

abbrev signedTest (p : ℕ) := scaledTest (testDifferential A K) (sign n) p

abbrev SignedCohomology (p : ℕ) := ContinuousDualComplex.Cohomology (signedTest A K n)
  (scaledTest_square _ (testDifferential_square A K) (sign n)) p

def signedEquiv (p : ℕ) : SignedCohomology A K n p ≃ₗ[ℂ] Cohomology A K p :=
  scaledCohomologyEquiv _ (testDifferential_square A K) (sign n) (sign_ne_zero n) p

end ANNS.ManifoldCurrents
