module

public import ANNS.ChapterI.EllipticSymbolPreimage

/-! # Uniform symbol estimates on the split frequency data
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

def highData (h : EllipticAt A x) (g : Fin r → FrequencyTest n)
    (b : Fin r) : FrequencyTest n :=
  ⟨SmoothFields.ofContDiff _ _ _ (contDiff_pi.mp (preimageValue_smooth h g) b),
    preimageValue_compact A x g b⟩

def lowData (g : FrequencyTest n) : FrequencyTest n :=
  ⟨SmoothFields.ofContDiff _ _ _ (lowFrequency_smooth.mul (smooth _ _ g.val)),g.property.mul_left⟩

theorem lowData_bound (g : FrequencyTest n) (w : List (Fin n)) (y : Euclidean n) :
    ‖derivativeWord w y * (lowData g).val.val y‖ ≤
      (‖angularUnit‖ ^ w.length * 2 ^ w.length) * ‖g.val.val y‖ := by
  change ‖_ * (lowFrequency y * g.val.val y)‖ ≤ _
  rcases le_total 2 ‖flatten n y‖ with h|h
  · rw [lowFrequency_zero h,zero_mul,mul_zero,norm_zero]
    positivity
  rw [← mul_assoc,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_of_le_one_right (norm_nonneg _) (lowFrequency_bound _)).trans
  exact (derivativeWord_le w y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity))

theorem highData_bound (h : EllipticAt A x) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ (ξ : Chart n) (v : Fiber r), ‖ξ‖ ^ m * ‖v‖ ≤ C * ‖symbol A x (realCovector ξ) v‖)
    (g : Fin r → FrequencyTest n) (w : List (Fin n)) (hw : w.length ≤ m)
    (b : Fin r) (y : Euclidean n) :
    ‖derivativeWord w y * (highData h g b).val.val y‖ ≤
      (‖angularUnit‖ ^ w.length * (C / ‖angularUnit ^ m‖)) * ∑ a, ‖(g a).val.val y‖ := by
  let v := preimageValue A x g y
  change ‖derivativeWord w y * v b‖ ≤ _
  rcases le_total ‖flatten n y‖ 1 with hy|hy
  · unfold v
    rw [preimageValue_zero g hy,Pi.zero_apply,mul_zero,norm_zero]
    positivity
  have hs : ‖angularUnit ^ m‖ * ‖symbol A x (realCovector (flatten n y)) v‖ ≤
      ∑ a,‖(g a).val.val y‖ := by
    rw [← norm_smul]
    refine (pi_le_sum _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [Pi.smul_apply,smul_eq_mul,preimageValue_symbol h,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (highFrequency_bound y)
  rw [norm_mul]
  calc
    _ ≤ (‖angularUnit‖ ^ w.length * ‖flatten n y‖ ^ m) * ‖v‖ := by
      apply mul_le_mul _ (norm_le_pi_norm v b) (norm_nonneg _) (by positivity)
      exact (derivativeWord_le w y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hw) (by positivity))
    _ ≤ ‖angularUnit‖ ^ w.length * (C * ‖symbol A x (realCovector (flatten n y)) v‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)
    _ = (‖angularUnit‖ ^ w.length * (C / ‖angularUnit ^ m‖)) *
        (‖angularUnit ^ m‖ * ‖symbol A x (realCovector (flatten n y)) v‖) := by
      have ha := norm_pos_iff.mpr (pow_ne_zero m angularUnit_ne)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end ANNS.EllipticLocal
