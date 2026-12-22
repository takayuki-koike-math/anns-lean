module

public import ANNSUeda.Suspension.GeneratorBasis

/-! # ANNS IV.7. The oriented exponential coordinate for the annular presentation (309). -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open Complex (I)
def scale : ℂ := -(2 * Real.pi * I)
def cyl (z : ℂ) := Complex.exp (scale * z)
def logarithm (ζ : ℂ) := Complex.log ζ / scale

theorem scale_ne : scale ≠ 0 := by
  unfold scale
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero)

theorem cyl_nonzero (z : ℂ) : cyl z ≠ 0 := Complex.exp_ne_zero _

theorem cyl_log {ζ : ℂ} (h : ζ ≠ 0) : cyl (logarithm ζ) = ζ := by
  rw [cyl,logarithm,mul_div_cancel₀ _ scale_ne,Complex.exp_log h]

theorem cyl_add (z w : ℂ) : cyl (z+w) = cyl z * cyl w := by
  rw [cyl,mul_add,Complex.exp_add];rfl

theorem cyl_zmul (m : ℤ) (z : ℂ) : cyl (m*z) = cyl z ^ m := by
  rw [cyl,mul_left_comm,Complex.exp_intCast_mul];rfl

theorem cyl_eq {z w : ℂ} : cyl z = cyl w ↔ ∃ m : ℤ,z = (m:ℂ) + w := by
  rw [cyl,cyl,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨-m,mul_left_cancel₀ scale_ne ?_⟩
    rw [h,Int.cast_neg]
    unfold scale
    ring
  · rintro ⟨m,rfl⟩
    refine ⟨-m,?_⟩
    rw [Int.cast_neg]
    unfold scale
    ring

theorem cyl_norm (z : ℂ) : ‖cyl z‖ = Real.exp (2 * Real.pi * z.im) := by
  rw [cyl,Complex.norm_exp]
  congr 1
  simp [scale,Complex.mul_re,Complex.mul_im]

theorem cyl_lt {z w : ℂ} : ‖cyl z‖ < ‖cyl w‖ ↔ z.im < w.im := by
  rw [cyl_norm,cyl_norm,Real.exp_lt_exp,mul_lt_mul_iff_right₀ (by positivity)]

theorem cyl_pos {z : ℂ} : 1 < ‖cyl z‖ ↔ 0 < z.im := by
  simpa [show cyl 0 = 1 by simp [cyl]] using (cyl_lt (z := 0) (w := z))

theorem cyl_neg {z : ℂ} : ‖cyl z‖ < 1 ↔ z.im < 0 := by
  simpa [show cyl 0 = 1 by simp [cyl]] using (cyl_lt (z := z) (w := 0))

theorem cyl_deriv (z : ℂ) : HasDerivAt cyl (cyl z * scale) z := by
  have h := ((hasDerivAt_id' z).const_mul scale).cexp
  rw [mul_one] at h
  exact h

theorem log_height {ζ : ℂ} (h : 1 < ‖ζ‖) : 0 < (logarithm ζ).im :=
  cyl_pos.mp (by rwa [cyl_log (norm_pos_iff.mp (lt_trans zero_lt_one h))])

end
end ANNS.ChapterIV.Suspension
