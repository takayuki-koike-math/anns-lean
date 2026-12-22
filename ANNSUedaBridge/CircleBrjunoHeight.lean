module

public import ANNSUedaBridge.CircleBrjunoRectangle

/-! # ANNS III.3.11. Uniform bounds for the coefficients on each horizontal line. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}


theorem Signal.line (h : Signal F r M) (l : ℤ) (hy : |y| ≤ r) :
    modeAt F l (y * I) = ∫ x in (0:ℝ)..1, wv (-l) x * F (x+y*I) := by
  rw [modeAt,h.slide l hy,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [wv_add]
  linear_combination (wv (-l) x * F (x+y*I)) * wv_inverse l (y*I)

theorem Signal.axis (h : Signal F r M) (l : ℤ) (hy : |y| ≤ r) :
    ‖modeAt F l (y*I)‖ ≤ M := by
  rw [h.line l hy]
  have a : ∀ x ∈ uIoc (0:ℝ) 1, ‖wv (-l) x * F (x+y*I)‖ ≤ M := by
    intro x _
    rw [norm_mul,wv_real_norm,one_mul]
    exact h.bound _ (line_mem hy x)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const a

theorem Signal.real_line (h : Signal F r M) (l : ℤ) :
    ‖coeff F l‖ ≤ M := by
  have t := h.axis l (by rw [abs_zero]; exact h.pos.le : |(0:ℝ)| ≤ r)
  simpa [modeAt,wv] using t

theorem Signal.height (h : Signal F r M) (l : ℤ) (hy : |y| ≤ r) :
    Real.exp (-(2*Real.pi*l)*y) * ‖coeff F l‖ ≤ M := by
  have t := h.axis l hy
  simpa only [modeAt,norm_mul,wv_norm,mul_im,ofReal_im,I_im,ofReal_re,zero_mul,add_zero,mul_one] using t

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
