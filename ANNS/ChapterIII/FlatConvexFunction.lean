module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # ANNS III.2.151. An explicit smooth convex function which is zero up to a prescribed level -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.QConvexity.Flatten

open Set Filter
open scoped Topology ContDiff
variable {x c t : ℝ}

/-- This function grows linearly at infinity. -/
def cut (c t : ℝ) := (t-c) * expNegInvGlue (t-c)

theorem smooth (c : ℝ) : ContDiff ℝ ∞ (cut c) :=
  (contDiff_id.sub contDiff_const).mul
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))

theorem flat (h : t ≤ c) : cut c t = 0 := by
  rw [cut,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]

theorem above (h : c < t) : cut c t = (t-c) * Real.exp (-(t-c)⁻¹) := by
  rw [cut,expNegInvGlue,ite_eq_right (sub_pos.mpr h).not_ge]

theorem positive (h : c < t) : 0 < cut c t := by
  rw [above h]
  exact mul_pos (sub_pos.mpr h) (Real.exp_pos _)

theorem nonnegative (c t : ℝ) : 0 ≤ cut c t := by
  rcases le_or_gt t c with h|h
  · exact (flat h).ge
  exact (positive h).le

theorem first (h : c < t) :
    deriv (cut c) t = Real.exp (-(t-c)⁻¹) * (1 + (t-c)⁻¹) := by
  have e : cut c =ᶠ[𝓝 t] (fun y => (y-c) * Real.exp (-(y-c)⁻¹)) :=
    (lt_mem_nhds h).mono fun _ hy => above hy
  have d : HasDerivAt (fun y : ℝ => y-c) 1 t := (hasDerivAt_id' t).sub_const c
  have i : t-c ≠ 0 := (sub_pos.mpr h).ne'
  rw [e.deriv_eq,(d.fun_mul (d.fun_inv i).fun_neg.exp).deriv]
  field_simp

theorem second (h : c < t) :
    deriv (deriv (cut c)) t = Real.exp (-(t-c)⁻¹) / (t-c)^3 := by
  have e : deriv (cut c) =ᶠ[𝓝 t] (fun y => Real.exp (-(y-c)⁻¹) * (1+(y-c)⁻¹)) :=
    (lt_mem_nhds h).mono fun _ hy => first hy
  have d : HasDerivAt (fun y : ℝ => y-c) 1 t := (hasDerivAt_id' t).sub_const c
  have i : t-c ≠ 0 := (sub_pos.mpr h).ne'
  rw [e.deriv_eq,((d.fun_inv i).fun_neg.exp.fun_mul ((d.fun_inv i).const_add 1)).deriv]
  field_simp
  ring

theorem zero_deriv {g : ℝ → ℝ} (d : Continuous (deriv g)) (a : ∀ x ≤ c, g x = 0)
    (i : t ≤ c) : deriv g t = 0 := by
  have r : Iio c ⊆ {x | deriv g x = 0} := by
    intro x hx
    have e : g =ᶠ[𝓝 x] fun _ => 0 :=
      (isOpen_Iio.eventually_mem hx).mono fun _ j => a _ (le_of_lt j)
    exact e.deriv_eq.trans (deriv_const _ _)
  exact closure_minimal r (isClosed_eq d continuous_const)
    (show t ∈ closure (Iio c) by rw [closure_Iio]; exact i)

theorem smooth_deriv (c : ℝ) : ContDiff ℝ ∞ (deriv (cut c)) :=
  ContDiff.deriv' (by simpa using smooth c)

theorem first_zero (h : t ≤ c) : deriv (cut c) t = 0 :=
  zero_deriv ((smooth c).continuous_deriv (by simp)) (fun _ i => flat i) h

theorem second_zero (h : t ≤ c) : deriv (deriv (cut c)) t = 0 :=
  zero_deriv ((smooth_deriv c).continuous_deriv (by simp)) (fun _ i => first_zero i) h

theorem first_pos (h : c < t) : 0 < deriv (cut c) t := by
  rw [first h]
  have i := sub_pos.mpr h
  positivity

theorem first_nonneg (c t : ℝ) : 0 ≤ deriv (cut c) t := by
  rcases le_or_gt t c with h|h
  · exact (first_zero h).ge
  exact (first_pos h).le

theorem second_nonneg (c t : ℝ) : 0 ≤ deriv (deriv (cut c)) t := by
  rcases le_or_gt t c with h|h
  · exact (second_zero h).ge
  rw [second h]
  have i := sub_pos.mpr h
  positivity

theorem increasing (c : ℝ) : StrictMonoOn (cut c) (Ici c) :=
  strictMonoOn_of_deriv_pos (convex_Ici c) (smooth c).continuous.continuousOn
    fun _ i => first_pos (by rwa [interior_Ici] at i)

theorem monotone (c : ℝ) : Monotone (cut c) :=
  monotone_of_deriv_nonneg ((smooth c).differentiable (by simp)) (first_nonneg c)

theorem convex (c : ℝ) : ConvexOn ℝ univ (cut c) :=
  convexOn_of_deriv2_nonneg' convex_univ ((smooth c).differentiable (by simp)).differentiableOn
    ((smooth_deriv c).differentiable (by simp)).differentiableOn
    (fun t _ => second_nonneg c t)

theorem unbounded (c : ℝ) : Tendsto (cut c) atTop atTop := by
  have i : Tendsto (fun x : ℝ => x-c) atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [eventually_ge_atTop (y+c)] with t h
    exact le_sub_iff_add_le.mpr h
  have j : Tendsto (fun x : ℝ => -(x-c)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_zero] using (tendsto_inv_atTop_zero.comp i).neg
  exact (i.atTop_mul_pos zero_lt_one (Real.tendsto_exp_nhds_zero_nhds_one.comp j)).congr'
    ((eventually_gt_atTop c).mono fun _ h => (above h).symm)

end ANNS.ChapterIII.QConvexity.Flatten



