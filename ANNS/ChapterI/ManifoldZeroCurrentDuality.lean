module

public import ANNS.ChapterI.FrechetZeroDuality
public import ANNS.ChapterI.ManifoldCurrentPeriods

/-! # I.8.50--51 at the zero test-form endpoint

All functionals on zero-forms are cycles. The quotient uses the actual
signed current boundary from one-forms, and its pairing is restriction
to actual closed zero-forms. Integration agrees with the zero-cycle
period functional already defined from genuine smooth simplices.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ManifoldCompactCurrent
open ManifoldSimplexCurrents ManifoldExteriorDerivative ManifoldDeRham TopologicalCohomology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldZeroCurrentDuality1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldZeroCurrentDuality2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldZeroCurrentDuality3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldZeroCurrentDuality4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance
local instance instManifoldZeroCurrentDuality5 (p : ℕ) : IsUniformAddGroup (SmoothForms (m := p) A) :=
  (A.formCover (Fin p)).compatible_uniformAddGroup
local instance instManifoldZeroCurrentDuality6 (p : ℕ) : CompleteSpace (SmoothForms (m := p) A) :=
  (A.formCover (Fin p)).compatible_complete
local instance instManifoldZeroCurrentDuality7 (p : ℕ) : FirstCountableTopology (SmoothForms (m := p) A) :=
  (A.formCover (Fin p)).compatible_firstCountable
local instance instManifoldZeroCurrentDuality8 (p : ℕ) : ContinuousSMul ℝ (SmoothForms (m := p) A) :=
  (A.formCover (Fin p)).compatible_continuousSMul_real
local instance instManifoldZeroCurrentDuality9 (p : ℕ) : PolynormableSpace ℂ (SmoothForms (m := p) A) :=
  ((A.formCover (Fin p)).withCoordinateSeminorms (Module.finBasis ℝ E)).toPolynormableSpace
local instance instManifoldZeroCurrentDuality10 (p : ℕ) : AddCommGroup (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.addCommGroup
local instance instManifoldZeroCurrentDuality11 (p : ℕ) : Module ℂ (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.module

abbrev ZeroCohomology (q : ℕ) := ZeroDualCohomology (smoothDCLM (p := 0) A) ((-1 : ℂ)^(q+1))

theorem zeroBoundary_apply (q : ℕ) (T : StrongDual ℂ (SmoothForms (m := 1) A)) :
    (((-1 : ℂ)^(q+1)) • ContinuousLinearMap.precomp ℂ (smoothDCLM (p := 0) A)) T=
      compactCurrentD (p := 0) A q T := rfl

def zeroPairing (q : ℕ) : ZeroCohomology A q →ₗ[ℂ] StrongDual ℂ (smoothDCLM (p := 0) A).ker :=
  zeroDualPairing _ _

theorem zeroPairing_mk (q : ℕ) (T : StrongDual ℂ (SmoothForms (m := 0) A))
    (η : (smoothDCLM (p := 0) A).ker) : zeroPairing A q (Submodule.Quotient.mk T) η=T η.val := rfl

def zeroDualityEquiv (q : ℕ) [T2Space (PositiveCohomology A 0)] :
    ZeroCohomology A q ≃ₗ[ℂ] StrongDual ℂ (smoothDCLM (p := 0) A).ker :=
  TopologicalCohomology.zeroDualityEquiv _ (smoothDCLM (p := 1) A) (consecutive_d_zero A 0)
    _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem zeroDualityEquiv_apply (q : ℕ) [T2Space (PositiveCohomology A 0)]
    (z : ZeroCohomology A q) : zeroDualityEquiv A q z=zeroPairing A q z := rfl

def finiteNextZeroDualityEquiv (q : ℕ) [FiniteDimensional ℂ (PositiveCohomology A 0)] :
    ZeroCohomology A q ≃ₗ[ℂ] StrongDual ℂ (smoothDCLM (p := 0) A).ker :=
  TopologicalCohomology.finiteNextZeroDualityEquiv _ (smoothDCLM (p := 1) A) (consecutive_d_zero A 0)
    _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

def zeroIntegrationClass (q : ℕ) (s : NearSimplex E M 0 →₀ ℂ) : ZeroCohomology A q :=
  Submodule.Quotient.mk (chainCurrent A s)

theorem zeroPairing_integrationClass (q : ℕ) (s : NearSimplex E M 0 →₀ ℂ) :
    zeroPairing A q (zeroIntegrationClass A q s)=periodZero A s := rfl

theorem zeroDualityEquiv_integrationClass (q : ℕ) [T2Space (PositiveCohomology A 0)]
    (s : NearSimplex E M 0 →₀ ℂ) :
    zeroDualityEquiv A q (zeroIntegrationClass A q s)=periodZero A s := rfl

end ANNS.ManifoldCompactCurrent
