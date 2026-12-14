module

public import ANNS.ChapterI.DistributionExtension
public import ANNS.ChapterI.TestFunctionComplete
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # ANNS I.6.50 and Mini-Exercise I.6.51: distributions on the real line

We use complex-valued compactly supported smooth test functions and their
actual strong continuous dual. The Heaviside calculation follows Appendix
pp. 836–837, using mathlib's compact-support fundamental theorem of calculus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.Distribution.RealLine

/-- The exact complex test-function space on the real line. -/
abbrev Tests := TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℂ ⊤

/-- Distributions carry the strong dual topology. -/
abbrev Space := StrongDual ℂ Tests

/-- Classical differentiation is continuous on the test-function LF space. -/
def testDeriv : Tests →L[ℂ] Tests := TestFunction.lineDerivCLM ℂ (1 : ℝ)

@[simp] theorem testDeriv_apply (φ : Tests) (x : ℝ) : testDeriv φ x = deriv φ x := by
  simp only [testDeriv, TestFunction.lineDerivCLM_apply, top_add, le_refl, ite_true]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

/-- The formal adjoint is minus the classical derivative. -/
def formalAdjoint : Tests →L[ℂ] Tests := -testDeriv

@[simp] theorem formalAdjoint_apply (φ : Tests) (x : ℝ) :
    formalAdjoint φ x = -deriv φ x := by
  change -(testDeriv φ x) = _
  rw [testDeriv_apply]

/-- I.6.50: differentiation as a continuous operator on the strong dual. -/
def derivative : Space →L[ℂ] Space := ANNS.Distribution.extend formalAdjoint

@[simp] theorem derivative_apply (u : Space) (φ : Tests) :
    derivative u φ = -u (testDeriv φ) := by
  change u (-testDeriv φ) = _
  exact map_neg u _

/-- Dirac evaluation, a continuous complex-linear functional. -/
def delta (x : ℝ) : Space where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const x

@[simp] theorem delta_apply (x : ℝ) (φ : Tests) : delta x φ = φ x := rfl

/-- A locally integrable function determines an actual continuous distribution. -/
def regular (f : ℝ → ℂ) (_hf : LocallyIntegrable f volume) : Space :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume f

theorem regular_apply (f : ℝ → ℂ) (hf : LocallyIntegrable f volume) (φ : Tests) :
    regular f hf φ = ∫ x, f x * φ x := by
  rw [regular, TestFunction.integralAgainstBilinCLM_eq_integral (hf.locallyIntegrableOn _)]
  simp only [ContinuousLinearMap.mul_apply', mul_comm]

/-- Integration over the positive half-line is the Heaviside distribution. -/
def heaviside : Space :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
    (volume.restrict (Ioi 0)) (fun _ : ℝ ↦ (1 : ℂ))

theorem heaviside_apply (φ : Tests) : heaviside φ = ∫ x in Ioi 0, φ x := by
  rw [heaviside, TestFunction.integralAgainstBilinCLM_eq_integral
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
  simp only [ContinuousLinearMap.mul_apply', mul_one]

/-- Mini-Exercise I.6.51(ii): the distributional derivative of Heaviside is Dirac at zero. -/
theorem derivative_heaviside : derivative heaviside = delta 0 := by
  ext φ
  rw [derivative_apply, heaviside_apply, delta_apply]
  simp_rw [testDeriv_apply]
  rw [HasCompactSupport.integral_Ioi_deriv_eq
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, neg_neg]

end ANNS.Distribution.RealLine
