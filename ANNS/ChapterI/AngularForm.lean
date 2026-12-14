module

public import ANNS.ChapterI.ExteriorTestDerivative
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The angular one-form of Mini-Exercise I.8.48

On the punctured complex plane, omega_z(v)=Im(v/z), embedded in the complex
scalars. This is the actual continuous alternating one-form, with the real
Fréchet exterior derivative used elsewhere in the project.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.AngularForm

def imaginaryAsReal : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

def coefficient : ℂ →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ) imaginaryAsReal).comp (ContinuousLinearMap.mul ℝ ℂ))

def omega (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ := coefficient z⁻¹

theorem omega_apply (z : ℂ) (v : Fin 1 → ℂ) : omega z v=((z⁻¹*v 0).im : ℂ) := rfl

theorem omega_smooth : ContDiffOn ℝ ∞ omega {z : ℂ | z ≠ 0} :=
  coefficient.contDiff.comp_contDiffOn (contDiffOn_id.inv fun _ hz ↦ hz)

theorem fderiv_omega {z : ℂ} (hz : z ≠ 0) (u : ℂ) :
    fderiv ℝ omega z u=coefficient (-(z⁻¹*u*z⁻¹)) := by
  have h := coefficient.hasFDerivAt.comp z (hasFDerivAt_inv' (𝕜 := ℝ) hz)
  exact congrArg (fun L ↦ L u) h.fderiv

theorem omega_closed {z : ℂ} (hz : z ≠ 0) : extDeriv omega z=0 := by
  ext v
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    fderiv_omega hz]
  change (∑ i : Fin 2,((-1 : ℤ)^i.val) • coefficient (-(z⁻¹*v i*z⁻¹)) (i.removeNth v))=0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_one_zsmul,← sub_eq_add_neg]
  change ((-(z⁻¹*v 0*z⁻¹)*v 1).im : ℂ)-((-(z⁻¹*v 1*z⁻¹)*v 0).im : ℂ)=0
  apply sub_eq_zero.mpr
  congr 2
  ring

/-- Source coordinates: (-y dx+x dy)/(x^2+y^2). -/
theorem omega_coordinates (z u : ℂ) :
    omega z (fun _ ↦ u)=((-z.im*u.re+z.re*u.im)/Complex.normSq z : ℝ) := by
  rw [omega_apply]
  congr 1
  simp only [Complex.mul_im,Complex.inv_re,Complex.inv_im]
  ring

end ANNS.AngularForm
