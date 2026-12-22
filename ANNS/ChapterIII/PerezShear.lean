module

public import ANNS.ChapterIII.PerezRadialLimits
public import ANNS.ChapterIII.PerezOmitted
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Set Filter Metric MeasureTheory Function
open scoped Topology Real ComplexConjugate

namespace ANNS.ChapterIII.Dynamics.Perez.Area

/-- The real-linear correction used to enclose the outer boundary by an ellipse. -/
def shear (b : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.id - b • Complex.conjCLE.toLinearEquiv.toLinearMap

theorem shear_apply (b z : ℂ) : shear b z = z - b * conj z := rfl

theorem shear_det (b : ℂ) : LinearMap.det (shear b) = 1 - ‖b‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, shear_apply]
  ring

theorem shear_image (b : ℂ) (s : Set ℂ) :
    volume.real (shear b '' s) = |1 - ‖b‖ ^ 2| * volume.real s := by
  rw [measureReal_def, Measure.addHaar_image_linearMap, shear_det,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def]

theorem disk_area {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0:ℂ) r) = π * r ^ 2 := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, mul_comm]
  rfl

theorem conformal_area {f : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ z ∈ s, DifferentiableAt ℂ f z) (hi : InjOn f s) :
    volume.real (f '' s) = ∫ z in s, ‖deriv f z‖ ^ 2 := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    hi (fun _ => (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  refine h.trans (setIntegral_congr_fun hs fun z hz => ?_)
  change |(fderiv ℝ f z).det| • (1:ℝ) = ‖deriv f z‖ ^ 2
  rw [Uniformization.Surface.Dipole.det (hd z hz), smul_eq_mul, mul_one]

end ANNS.ChapterIII.Dynamics.Perez.Area
