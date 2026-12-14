module

public import ANNS.ChapterI.PuncturedExponentialPrimitive

/-! # The translation defect of a primitive equals the actual circle integral

This proves the monodromy formula for every smooth closed one-form on C*.
Zero period makes the primitive constant on every exponential fiber.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory ContinuousAlternatingMap
open scoped ContDiff

namespace ANNS.PuncturedDeRham
open AngularForm

def period (η : ℂ → OneForm) : ℂ :=
  ∫ t in (0 : ℝ)..1,η (circle t) (fun _ ↦ circle t*turn)

theorem period_eq_integral (η : ℂ → OneForm) :
    period η=∫ t in (0 : ℝ)..1,η (circle t) (fun _ ↦ deriv circle t) := by
  unfold period
  apply intervalIntegral.integral_congr
  intro t _
  change η (circle t) (fun _ ↦ circle t*turn)=η (circle t) (fun _ ↦ deriv circle t)
  rw [(circle_hasDerivAt t).deriv]
  rfl

theorem circle_continuous : Continuous circle :=
  continuous_iff_continuousAt.mpr (fun t ↦ (circle_hasDerivAt t).continuousAt)

theorem period_integrand_continuous {η : ℂ → OneForm}
    (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) :
    Continuous (fun t : ℝ ↦ η (circle t) (fun _ ↦ circle t*turn)) := by
  have hc : Continuous (fun t ↦ η (circle t)) :=
    hη.continuousOn.comp_continuous circle_continuous (fun t ↦ circle_ne_zero t)
  exact ((ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).symm.continuous.comp hc).clm_apply
    (circle_continuous.mul continuous_const)

theorem period_primitive {η : ℂ → OneForm} (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0})
    (hc : ∀ z,z ≠ 0 → extDeriv η z=0) :
    period η=coverPrimitive η turn-coverPrimitive η 0 := by
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ ↦ turn*(s : ℂ)) turn t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul turn
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ coverPrimitive η (turn*(s : ℂ)))
      (η (circle t) (fun _ ↦ circle t*turn)) t := by
    have hg : HasFDerivAt (coverPrimitive η)
        (fderiv ℝ (coverPrimitive η) (turn*(t : ℂ))) (turn*(t : ℂ)) :=
      ((coverPrimitive_smooth hη).differentiable (by simp) _).hasFDerivAt
    have h := hg.comp_hasDerivAt t (ht t)
    rw [coverPrimitive_fderiv hη hc] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hd t) ((period_integrand_continuous hη).intervalIntegrable 0 1)
  simpa only [period,Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero] using h

theorem primitive_monodromy {η : ℂ → OneForm} (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0})
    (hc : ∀ z,z ≠ 0 → extDeriv η z=0) (z : ℂ) :
    coverPrimitive η (z+turn)-coverPrimitive η z=period η := by
  rw [FormHomotopy.translation_difference_constant (coverPrimitive_smooth hη) turn
    (coverPrimitive_derivative_periodic hη hc),period_primitive hη hc]

theorem primitive_periodic_of_period_zero {η : ℂ → OneForm}
    (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) (hc : ∀ z,z ≠ 0 → extDeriv η z=0)
    (hp : period η=0) : Periodic (coverPrimitive η) turn := by
  intro z
  apply sub_eq_zero.mp
  rw [primitive_monodromy hη hc,hp]

theorem primitive_equal_on_fibers {η : ℂ → OneForm}
    (hη : ContDiffOn ℝ ∞ η {z : ℂ | z ≠ 0}) (hc : ∀ z,z ≠ 0 → extDeriv η z=0)
    (hp : period η=0) (z w : ℂ) (he : Complex.exp z=Complex.exp w) :
    coverPrimitive η z=coverPrimitive η w := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  rw [hk]
  exact ((primitive_periodic_of_period_zero hη hc hp).int_mul k) w

end ANNS.PuncturedDeRham
