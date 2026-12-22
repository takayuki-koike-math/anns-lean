module

public import ANNSUedaBridge.CylinderSolution

/-! # ANNS III.3.12. Asymptotics of the nonzero modes. -/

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


theorem lower_shift (d : Decays f M) (hk : 0 < k+a) (ha : |a| ≤ 1) (y : ℝ) :
    ‖lower k f y‖ ≤ Real.exp (a*y) * (M/(k+a)) := by
  have ht : ∀ᵐ t ∂volume.restrict (Iic y), ‖weighted k f t‖ ≤ Real.exp ((k+a)*t)*M := by
    filter_upwards with t
    rw [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (d.le t) (Real.exp_pos _).le).trans ?_
    rw [envelope,mul_comm M,← mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ d.nonneg
    rw [Real.exp_le_exp,add_mul]
    have h := (neg_le_neg (show |a*t| ≤ |t| by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha)).trans (neg_abs_le (a*t))
    exact add_le_add_right h _
  have h := norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hk y).mul_const M) ht
  rw [integral_mul_const,integral_exp_mul_Iic hk] at h
  rw [lower,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [add_mul,Real.exp_add,Real.exp_neg]
  field_simp


end Renormalization
end
end ANNS.ChapterIII.Dynamics
