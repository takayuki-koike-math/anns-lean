module

public import ANNS.ChapterI.BundleFlatComplex
public import ANNS.ChapterI.FrechetDualDimensions
public import ANNS.ChapterI.SignedDualCohomology
public import ANNS.ChapterI.SmoothBundleSeminorms

/-! # I.8.50 for possibly nontrivial bundles in actual parallel frames

The form spaces and signed strong-dual differentials are those of the
constructed bundle connection. Flatness is supplied as vanishing local
connection matrices in parallel frames; square-zero follows from the
previous file. The global bundle is not assumed trivial. Identifying every
abstract Cousin flat bundle with such a native smooth atlas remains separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.BundleConnection
open TopologicalCohomology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

local instance instBundleFlatCurrentDuality1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatCurrentDuality2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatCurrentDuality3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatCurrentDuality4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance instBundleFlatCurrentDuality5 (p : ℕ) : IsUniformAddGroup (Forms A p) :=
  (A.formCover (Fin p)).compatible_uniformAddGroup
local instance instBundleFlatCurrentDuality6 (p : ℕ) : CompleteSpace (Forms A p) := (A.formCover (Fin p)).compatible_complete
local instance instBundleFlatCurrentDuality7 (p : ℕ) : FirstCountableTopology (Forms A p) :=
  (A.formCover (Fin p)).compatible_firstCountable
local instance instBundleFlatCurrentDuality8 (p : ℕ) : ContinuousSMul ℝ (Forms A p) :=
  (A.formCover (Fin p)).compatible_continuousSMul_real
local instance instBundleFlatCurrentDuality9 (p : ℕ) : PolynormableSpace ℂ (Forms A p) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace
local instance instBundleFlatCurrentDuality10 (p : ℕ) : AddCommGroup (smoothDCLM (p := p) A Γ).ker :=
  (smoothDCLM (p := p) A Γ).ker.addCommGroup
local instance instBundleFlatCurrentDuality11 (p : ℕ) : Module ℂ (smoothDCLM (p := p) A Γ).ker :=
  (smoothDCLM (p := p) A Γ).ker.module

abbrev PositiveCohomology (p : ℕ) := TopologicalCohomology.Cohomology
  (smoothDCLM (p := p) A Γ) (smoothDCLM (p := p+1) A Γ) (smoothDCLM_square_parallel A Γ hΓ p)

abbrev CompactCurrentCycles (p q : ℕ) :=
  signedCycles (smoothDCLM (p := p) A Γ) ((-1 : ℂ)^(q+2))

abbrev CompactCurrentCohomology (p q : ℕ) := SignedDualCohomology
  (smoothDCLM (p := p) A Γ) (smoothDCLM (p := p+1) A Γ) (smoothDCLM_square_parallel A Γ hΓ p)
    ((-1 : ℂ)^(q+2)) ((-1 : ℂ)^(q+1))

def compactCurrentBoundary (p q : ℕ) : StrongDual ℂ (Forms A (p+2)) →L[ℂ] CompactCurrentCycles A Γ p q :=
  signedBoundary _ _ (smoothDCLM_square_parallel A Γ hΓ p) ((-1 : ℂ)^(q+2)) ((-1 : ℂ)^(q+1))

theorem compactCurrentCycles_iff (p q : ℕ) (T : StrongDual ℂ (Forms A (p+1))) :
    T ∈ CompactCurrentCycles A Γ p q ↔ compactCurrentD (p := p) A Γ (q+1) T=0 := Iff.rfl

theorem compactCurrentBoundary_val (p q : ℕ) (T : StrongDual ℂ (Forms A (p+2))) :
    (compactCurrentBoundary A Γ hΓ p q T).val=compactCurrentD (p := p+1) A Γ q T := rfl

def compactCurrentPairing (p q : ℕ) :
    CompactCurrentCohomology A Γ hΓ p q →ₗ[ℂ] StrongDual ℂ (PositiveCohomology A Γ hΓ p) :=
  signedPairing _ _ (smoothDCLM_square_parallel A Γ hΓ p) _ _
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem compactCurrentPairing_mk (p q : ℕ) (T : CompactCurrentCycles A Γ p q)
    (η : (smoothDCLM (p := p+1) A Γ).ker) :
    compactCurrentPairing A Γ hΓ p q (Submodule.Quotient.mk T) (Submodule.Quotient.mk η)=T.val η.val := rfl

def compactCurrentDualityEquiv (p q : ℕ) [T2Space (PositiveCohomology A Γ hΓ (p+1))] :
    CompactCurrentCohomology A Γ hΓ p q ≃ₗ[ℂ] StrongDual ℂ (PositiveCohomology A Γ hΓ p) :=
  (signedDualEquiv _ _ (smoothDCLM_square_parallel A Γ hΓ p) _ _
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).trans
    (TopologicalCohomology.dualityEquiv _ _ (smoothDCLM (p := p+2) A Γ)
      (smoothDCLM_square_parallel A Γ hΓ p) (smoothDCLM_square_parallel A Γ hΓ (p+1)))

theorem compactCurrentDualityEquiv_apply (p q : ℕ) [T2Space (PositiveCohomology A Γ hΓ (p+1))]
    (z : CompactCurrentCohomology A Γ hΓ p q) :
    compactCurrentDualityEquiv A Γ hΓ p q z=compactCurrentPairing A Γ hΓ p q z := rfl

def finiteCurrentAlgebraicDualEquiv (p q : ℕ)
    [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ p)]
    [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ (p+1))] :
    CompactCurrentCohomology A Γ hΓ p q ≃ₗ[ℂ] Module.Dual ℂ (PositiveCohomology A Γ hΓ p) :=
  (signedDualEquiv _ _ (smoothDCLM_square_parallel A Γ hΓ p) _ _
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).trans
    (TopologicalCohomology.finiteAlgebraicDualEquiv _ _ (smoothDCLM (p := p+2) A Γ)
      (smoothDCLM_square_parallel A Γ hΓ p) (smoothDCLM_square_parallel A Γ hΓ (p+1)))

theorem compactCurrent_finrank (p q : ℕ)
    [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ p)]
    [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ (p+1))] :
    Module.finrank ℂ (CompactCurrentCohomology A Γ hΓ p q)=
      Module.finrank ℂ (PositiveCohomology A Γ hΓ p) := by
  rw [(finiteCurrentAlgebraicDualEquiv A Γ hΓ p q).finrank_eq]
  exact Subspace.dual_finrank_eq

end ANNS.BundleConnection
