module

public import ANNS.ChapterIII.PositiveScalarImage

/-! # ANNS III.2.96. A complex integrable density gives a linear combination of four finite Borel measures -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Coefficients

open MeasureTheory Filter Set Complex
open scoped Topology Classical BoundedContinuousFunction

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] {D : Set X} {μ : Measure Y} {τ : Y → X}

theorem weighted_real (ht : AEMeasurable τ μ) (hd : ∀ᵐ y ∂μ,τ y ∈ D)
    {f : Y → ℝ} (hf : Integrable f μ) :
    weighted τ μ (fun y ↦ (f y : ℂ)) ∈ measures D := by
  have he : weighted τ μ (fun y ↦ (f y : ℂ)) =
      weighted τ μ (fun y ↦ ((f y + |f y| : ℝ) : ℂ)) -
        weighted τ μ (fun y ↦ ((|f y| : ℝ) : ℂ)) := by
    funext a
    rw [Pi.sub_apply]
    unfold weighted
    dsimp only
    erw [← integral_sub (product_integrable ht (hf.add hf.abs).ofReal a)
      (product_integrable ht hf.abs.ofReal a)]
    simp [mul_add]
  rw [he]
  exact (measures D).sub_mem (weighted_nn ht hd (hf.add hf.abs)
    (fun y ↦ by linarith [neg_le_abs (f y)]))
    (weighted_nn ht hd hf.abs (fun _ ↦ abs_nonneg _))

theorem weighted_complex (ht : AEMeasurable τ μ) (hd : ∀ᵐ y ∂μ,τ y ∈ D)
    {f : Y → ℂ} (hf : Integrable f μ) : weighted τ μ f ∈ measures D := by
  have h₁ : Integrable (fun y ↦ (f y).re) μ := hf.re
  have h₂ : Integrable (fun y ↦ (f y).im) μ := hf.im
  have he : weighted τ μ f =
      weighted τ μ (fun y ↦ ((f y).re : ℂ)) +
        I • weighted τ μ (fun y ↦ ((f y).im : ℂ)) := by
    funext a
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold weighted
    dsimp only
    rw [← integral_const_mul]
    erw [← integral_add (product_integrable ht h₁.ofReal a)
      ((product_integrable ht h₂.ofReal a).const_mul I)]
    apply integral_congr_ae
    filter_upwards with y
    change a (τ y) * f y = a (τ y) * ((f y).re : ℂ) + I * (a (τ y) * ((f y).im : ℂ))
    rw [mul_left_comm I,← mul_add,mul_comm I,Complex.re_add_im]
  rw [he]
  exact (measures D).add_mem (weighted_real ht hd h₁)
    ((measures D).smul_mem I (weighted_real ht hd h₂))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Coefficients
