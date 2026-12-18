module

public import ANNS.ChapterIII.TripleCutoff

/-! # ANNS III.2.92. The cutoff trace is continuous and linear on each complex ray over the reals. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

theorem trace_zero : traceFn 0 = 0 := by simp [traceFn]

theorem trace_cont : Continuous traceFn := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,fun y hy ↦ ?_⟩
    rw [trace_zero,dist_zero_right,traceFn,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ cutoff y from smoothTransition.nonneg _)]
    rw [dist_zero_right] at hy
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (show cutoff y ≤ 1 from smoothTransition.le_one _)) ?_
    exact lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm y 0)) hy
  exact (trace_smooth hx).continuousAt

theorem cutoff_smul {a : ℂ} (ha : a ≠ 0) (z : H 2) : cutoff (a • z) = cutoff z := by
  have hs : square (a • z) = ‖a‖^2 * square z := by
    simp [square,FubiniStudy.sq,mul_add,Pi.smul_apply,mul_pow]
  have h : angle (a • z) = angle z := by
    rw [angle,angle,hs,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      ← mul_sub,norm_mul,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))]
  rw [cutoff,h,cutoff]

theorem trace_ray (a : ℂ) (z : H 2) : traceFn (a • z) = cutoff z * ((a • z) 0).re := by
  by_cases h : a = 0
  · simp [h,trace_zero]
  rw [traceFn,cutoff_smul h]

theorem trace_smul (a : ℝ) (z : H 2) : traceFn ((a:ℂ) • z) = a * traceFn z := by
  rw [trace_ray,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,traceFn,mul_left_comm]

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
