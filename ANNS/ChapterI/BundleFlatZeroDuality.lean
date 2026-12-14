module

public import ANNS.ChapterI.BundleFlatCurrentDuality
public import ANNS.ChapterI.BundleLocallyConstantConnection
public import ANNS.ChapterI.FrechetZeroDuality

/-! # The zero-form endpoint for compact currents with flat bundle coefficients

The original cohomology is the actual kernel of the constructed connection.
The dual group is the cokernel of its actual signed transpose. Both the
Hausdorff-next-group version and the finite-dimensional conclusion are
available for nontrivial bundles, including locally constant native frames.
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

local instance instBundleFlatZeroDuality1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatZeroDuality2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatZeroDuality3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleFlatZeroDuality4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance
local instance instBundleFlatZeroDuality5 (p : ℕ) : IsUniformAddGroup (Forms A p) :=
  (A.formCover (Fin p)).compatible_uniformAddGroup
local instance instBundleFlatZeroDuality6 (p : ℕ) : CompleteSpace (Forms A p) := (A.formCover (Fin p)).compatible_complete
local instance instBundleFlatZeroDuality7 (p : ℕ) : FirstCountableTopology (Forms A p) :=
  (A.formCover (Fin p)).compatible_firstCountable
local instance instBundleFlatZeroDuality8 (p : ℕ) : ContinuousSMul ℝ (Forms A p) :=
  (A.formCover (Fin p)).compatible_continuousSMul_real
local instance instBundleFlatZeroDuality9 (p : ℕ) : PolynormableSpace ℂ (Forms A p) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace
local instance instBundleFlatZeroDuality10 (p : ℕ) : AddCommGroup (smoothDCLM (p := p) A Γ).ker :=
  (smoothDCLM (p := p) A Γ).ker.addCommGroup
local instance instBundleFlatZeroDuality11 (p : ℕ) : Module ℂ (smoothDCLM (p := p) A Γ).ker :=
  (smoothDCLM (p := p) A Γ).ker.module

abbrev ZeroCohomology := (smoothDCLM (p := 0) A Γ).ker

abbrev ZeroCompactCurrentCohomology (q : ℕ) :=
  ZeroDualCohomology (smoothDCLM (p := 0) A Γ) ((-1 : ℂ)^(q+1))

theorem zeroCompactCurrentBoundary_apply (q : ℕ) (T : StrongDual ℂ (Forms A 1)) :
    zeroDualBoundary (smoothDCLM (p := 0) A Γ) ((-1 : ℂ)^(q+1)) T=
      compactCurrentD (p := 0) A Γ q T := rfl

def zeroCompactCurrentPairing (q : ℕ) :
    ZeroCompactCurrentCohomology A Γ q →ₗ[ℂ] StrongDual ℂ (ZeroCohomology A Γ) :=
  zeroDualPairing _ _

theorem zeroCompactCurrentPairing_mk (q : ℕ) (T : StrongDual ℂ (Forms A 0)) (η : ZeroCohomology A Γ) :
    zeroCompactCurrentPairing A Γ q (Submodule.Quotient.mk T) η=T η.val := rfl

def zeroCompactCurrentDualityEquiv (q : ℕ) [T2Space (PositiveCohomology A Γ hΓ 0)] :
    ZeroCompactCurrentCohomology A Γ q ≃ₗ[ℂ] StrongDual ℂ (ZeroCohomology A Γ) :=
  TopologicalCohomology.zeroDualityEquiv _ (smoothDCLM (p := 1) A Γ)
    (smoothDCLM_square_parallel A Γ hΓ 0) _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem zeroCompactCurrentDualityEquiv_apply (q : ℕ) [T2Space (PositiveCohomology A Γ hΓ 0)]
    (z : ZeroCompactCurrentCohomology A Γ q) :
    zeroCompactCurrentDualityEquiv A Γ hΓ q z=zeroCompactCurrentPairing A Γ q z := rfl

def finiteZeroCompactCurrentAlgebraicDualEquiv (q : ℕ)
    [FiniteDimensional ℂ (ZeroCohomology A Γ)] [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ 0)] :
    ZeroCompactCurrentCohomology A Γ q ≃ₗ[ℂ] Module.Dual ℂ (ZeroCohomology A Γ) :=
  finiteZeroAlgebraicDualEquiv _ (smoothDCLM (p := 1) A Γ)
    (smoothDCLM_square_parallel A Γ hΓ 0) _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

include hΓ in
theorem zeroCompactCurrent_finrank (q : ℕ)
    [FiniteDimensional ℂ (ZeroCohomology A Γ)] [FiniteDimensional ℂ (PositiveCohomology A Γ hΓ 0)] :
    Module.finrank ℂ (ZeroCompactCurrentCohomology A Γ q)=Module.finrank ℂ (ZeroCohomology A Γ) := by
  rw [(finiteZeroCompactCurrentAlgebraicDualEquiv A Γ hΓ q).finrank_eq]
  exact Subspace.dual_finrank_eq

end ANNS.BundleConnection
