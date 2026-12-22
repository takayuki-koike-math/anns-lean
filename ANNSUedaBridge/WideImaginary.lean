module

public import ANNSUedaBridge.WideDifference

/-! # ANNS III.3.11. Bounding the antisymmetric part by mean height, independently of the map. -/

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
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem Wide.difference (a : Wide V F θ r) (hy : 0 < y) (l : y ≤ r) (p : ℤ) :
    ‖modeAt (motion F θ) p (y*I) - conj (modeAt (motion F θ) (-p) (y*I))‖ ≤ 4*y := by
  obtain ⟨M,h⟩ := a.signal
  have m : |y| ≤ r := by rwa [abs_of_pos hy]
  let g := fun x : ℝ => (motion F θ (x+y*I)).im
  have c : Continuous g := Complex.continuous_im.comp (h.horizontal m)
  have v : (∫ x in (0:ℝ)..1, g x) = 0 := h.im_zero a.axis m
  rw [h.difference m]
  apply (intervalIntegral.norm_integral_le_of_norm_le (g := fun x => 2*(g x+2*y))
    zero_le_one _ (by apply Continuous.intervalIntegrable; fun_prop)).trans
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (c.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const,v]
    simp
    linarith
  · refine Eventually.of_forall fun x _ => ?_
    rw [norm_mul,wv_real_norm,one_mul,Complex.sub_conj,norm_mul,norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (a.line_imag hy l x) (by norm_num)

theorem Wide.growth (a : Wide V F θ r) (hy : 0 < y) (l : y ≤ r) (p : ℤ) :
    Real.exp (-(2*Real.pi*p)*y) * ‖coeff (motion F θ) p‖ ≤
      4*y + Real.exp ((2*Real.pi*p)*y) * ‖coeff (motion F θ) p‖ := by
  have b := (norm_le_norm_sub_add _ _).trans (add_le_add (a.difference hy l p) le_rfl)
  rw [Complex.norm_conj] at b
  simp only [modeAt,norm_mul,wv_norm,mul_im,ofReal_im,I_im,ofReal_re,zero_mul,add_zero,
    mul_one,Int.cast_neg,mul_neg,neg_neg] at b
  rw [← a.axis.coefficients p,Complex.norm_conj] at b
  exact b

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
