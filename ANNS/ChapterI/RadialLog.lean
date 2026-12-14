module

public import ANNS.ChapterI.SubmeanL1
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Nonnegative smooth annular kernels and regularized logarithms
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

def step (t : ℝ) : ℝ := smoothTransition (t-1)
def bump := deriv step

@[fun_prop] theorem step_smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem step_zero (ht : t ≤ 1) : step t = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)

theorem step_one (ht : 2 ≤ t) : step t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem step_mono : Monotone step := fun _ _ h ↦
  Real.smoothTransition.monotone (sub_le_sub h le_rfl)

theorem step_deriv (t : ℝ) : HasDerivAt step (bump t) t :=
  ((contDiff_infty_iff_deriv.mp step_smooth).1 t).hasDerivAt

@[fun_prop] theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (contDiff_infty_iff_deriv.mp step_smooth).2

theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := step_mono.deriv_nonneg

theorem bump_zero (ht : 2 < t) : bump t = 0 := by
  have h : step =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs using step_one (le_of_lt hs)
  exact (step_deriv t).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h)

def slope (a t : ℝ) := step (t/a) / t
def L (a t : ℝ) := log (2*a) + ∫ x in (2*a)..t,slope a x
def k (a t : ℝ) := bump (t/a) / a

theorem slope_zero (ha : 0 < a) (ht : t ≤ a) : slope a t = 0 := by
  rw [slope,step_zero ((div_le_one ha).mpr ht),zero_div]

theorem slope_smooth (ha : 0 < a) : ContDiff ℝ ∞ (slope a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ha] with y hy using slope_zero ha (le_of_lt hy)
  · exact ((step_smooth.comp (contDiff_id.div_const a)).contDiffAt).div contDiffAt_id h

theorem L_deriv (ha : 0 < a) (t : ℝ) : HasDerivAt (L a) (slope a t) t := by
  have h := (slope_smooth ha).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add _

theorem L_smooth (ha : 0 < a) : ContDiff ℝ ∞ (L a) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x ↦ (L_deriv ha x).differentiableAt,?_⟩
  rw [show deriv (L a) = slope a from funext fun x ↦ (L_deriv ha x).deriv]
  exact slope_smooth ha

theorem L_log (ha : 0 < a) (ht : 2*a ≤ t) : L a t = log t := by
  have h : ∀ x ∈ uIcc (2*a) t,HasDerivAt log (slope a x) x := by
    rw [uIcc_of_le ht]
    intro x hx
    have hx' : 0 < x := (by positivity : 0 < 2*a).trans_le hx.1
    rw [slope,step_one ((le_div_iff₀ ha).mpr hx.1),one_div]
    exact hasDerivAt_log hx'.ne'
  rw [L,intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((slope_smooth ha).continuous.intervalIntegrable _ _)]
  ring

theorem L_mono (ha : 0 < a) : Monotone (L a) := by
  apply monotone_of_deriv_nonneg (fun x ↦ (L_deriv ha x).differentiableAt)
  intro x
  rw [(L_deriv ha x).deriv]
  rcases le_or_gt x a with h|h
  · rw [slope_zero ha h]
  exact div_nonneg (smoothTransition.nonneg _) (ha.trans h).le

theorem L_scale (ha : 0 < a) (hd : a ≤ d) (t : ℝ) : L a t ≤ L d t := by
  have hp := ha.trans_le hd
  have h : Monotone (L a - L d) := by
    have H (x : ℝ) := (L_deriv ha x).sub (L_deriv hp x)
    apply monotone_of_deriv_nonneg (fun x ↦ (H x).differentiableAt)
    intro x
    rw [(H x).deriv,sub_nonneg]
    rcases le_or_gt x a with e|e
    · rw [slope_zero ha e,slope_zero hp (e.trans hd)]
    exact div_le_div_of_nonneg_right
      (step_mono (div_le_div_of_nonneg_left (ha.trans e).le ha hd)) (ha.trans e).le
  let s := max t (2*d)
  have hs : 2*d ≤ s := le_max_right _ _
  have e := h (show t ≤ s from le_max_left _ _)
  rw [Pi.sub_apply,Pi.sub_apply,L_log hp hs,L_log ha (by linarith : 2*a ≤ s),sub_self] at e
  exact sub_nonpos.mp e

theorem L_bounds (ha : 0 < a) (ht : 0 < t) (h : 2*a ≤ 1) : |L a t| ≤ |log t| := by
  rcases le_total (2*a) t with e|e
  · rw [L_log ha e]
  have e1 := L_mono ha e
  rw [L_log ha le_rfl] at e1
  have e2 := L_scale (half_pos ht) (by linarith : t/2 ≤ a) t
  rw [L_log (half_pos ht) (by linarith : 2*(t/2) ≤ t)] at e2
  rw [abs_of_nonpos (e1.trans (log_nonpos (by positivity) h)),abs_of_nonpos
    (log_nonpos ht.le (e.trans h))]
  exact neg_le_neg e2

theorem scale_deriv (a : ℝ) (t : ℝ) :
    HasDerivAt (fun x ↦ x * slope a x) (k a t) t := by
  have he : (fun x ↦ x * slope a x) = fun x ↦ step (x/a) := by
    funext x
    rcases eq_or_ne x 0 with hx|hx
    · simp [hx,step_zero (show (0:ℝ) ≤ 1 by norm_num)]
    exact mul_div_cancel₀ _ hx
  rw [he]
  convert! (step_deriv (t/a)).comp t ((hasDerivAt_id' t).div_const a) using 1
  simp [k,div_eq_mul_inv]

end Radial

end ANNS.OneVariable
