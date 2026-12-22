module

public import ANNSUedaBridge.CylinderPrimitive

/-! # ANNS III.3.12. Uniform estimates independent of the horizontal frequency. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


theorem lower_norm (d : Decays f M) (hk : 0 ≤ k) (y : ℝ) : ‖lower k f y‖ ≤ 2*M := by
  have hc : Integrable (fun t => Real.exp (k*y)*M * envelope t) :=
    envelope_integral.1.const_mul _
  have ht : ∀ᵐ t ∂volume.restrict (Iic y),
      ‖weighted k f t‖ ≤ Real.exp (k*y)*M * envelope t := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht'
    rw [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' hk)) (d.le _)
      (norm_nonneg _) (Real.exp_pos _).le
  have h := (norm_integral_le_of_norm_le hc.integrableOn ht).trans
    (setIntegral_le_integral hc (Eventually.of_forall fun t =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le d.nonneg) (envelope_pos _).le))
  rw [integral_const_mul,envelope_integral.2] at h
  rw [lower,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,mul_comm]

theorem lower_mul (d : Decays f M) (hk : 0 ≤ k) (y : ℝ) : k*‖lower k f y‖ ≤ M := by
  rcases hk.eq_or_lt with he|hp
  · rw [← he,zero_mul]
    exact d.nonneg
  have ht : ∀ᵐ t ∂volume.restrict (Iic y), ‖weighted k f t‖ ≤ Real.exp (k*t)*M := by
    filter_upwards with t
    rw [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (d.sup _) (Real.exp_pos _).le
  have h := norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hp y).mul_const M) ht
  rw [integral_mul_const,integral_exp_mul_Iic hp] at h
  rw [lower,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    hk).trans_eq ?_
  rw [Real.exp_neg]
  field_simp

end Renormalization
end
end ANNS.ChapterIII.Dynamics
