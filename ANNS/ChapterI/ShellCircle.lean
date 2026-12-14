module

public import ANNS.ChapterI.ShellPrecise

/-! # Recovering small circle estimates from annular ones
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

open TopologicalSpace
variable {Ω : Opens ℂ}

theorem bump_left (ht : t < 1) : bump t = 0 := by
  have h : step =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with s hs using step_zero (le_of_lt hs)
  exact (step_deriv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h)

theorem shell_angular (a : ℝ) (c : ℂ) (r : ℝ) (f : ℂ → ℝ) :
    circleAverage (fun x ↦ shell a c x * f x) c r =
      k a (r^2) * circleAverage f c r := by
  rw [← smul_eq_mul,← circleAverage_smul]
  apply circleAverage_congr_sphere
  intro x hx
  change k a (‖x-c‖^2) * f x = k a (r^2) * f x
  rw [mem_sphere_iff_norm.mp hx,sq_abs]

theorem shell_compare {f g : ℂ → ℝ} (ha : 0 < a)
    (hi : Integrable (fun x ↦ shell a z x * f x))
    (hj : Integrable (fun x ↦ shell a z x * g x))
    (h : ∀ r : ℝ,0 < r → a ≤ r^2 → r ≤ √(2*a) →
      CircleIntegrable f z r ∧ CircleIntegrable g z r ∧ circleAverage f z r ≤ circleAverage g z r) :
    mean a f z ≤ mean a g z := by
  refine mul_le_mul_of_nonneg_left (sub_nonneg.mp ?_) (by positivity)
  rw [← integral_sub hj hi]
  apply polar_pos (c := z)
  intro r hr
  simp_rw [← mul_sub]
  rw [shell_angular]
  rcases lt_or_ge (r^2) a with hl|hl
  · rw [k,bump_left ((div_lt_one ha).mpr hl),zero_div,zero_mul]
  rcases le_or_gt r (√(2*a)) with hu|hu
  · obtain ⟨hf,hg,hle⟩ := h r hr hl hu
    rw [circleAverage_fun_sub hg hf]
    exact mul_nonneg (div_nonneg (bump_nonneg _) ha.le) (sub_nonneg.mpr hle)
  · have he := (sqrt_lt (by positivity) hr.le).mp hu
    rw [k,bump_zero ((lt_div_iff₀ ha).mpr he),zero_div,zero_mul]

theorem mean_const (ha : 0 < a) (z : ℂ) (b : ℝ) : mean a (fun _ ↦ b) z = b := by
  rw [mean,integral_mul_const,shell_mass ha,inv_mul_cancel_left₀ pi_ne_zero]

theorem weak_circle {f : ℂ → ℝ} {K : Set ℂ} (hz : K ∈ 𝓝 z)
    (hc : ∀ a : ℝ,0 < a → disk a z ⊆ K →
      Integrable (fun y ↦ shell a z y * f y) ∧ f z ≤ mean a f z)
    (hi : ∀ r : ℝ,0 < r → closedBall z r ⊆ K → CircleIntegrable f z r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ,0 < r ∧ closedBall z r ⊆ K ∧ f z < circleAverage f z r + ε * r^2 := by
  obtain ⟨a,ha,hs⟩ := (shell_nhds hz).exists
  obtain ⟨hj,hf⟩ := hc a ha hs
  by_contra! h
  have H : mean a f z ≤ mean a (fun _ ↦ f z - ε*a) z := by
    apply shell_compare ha hj ((shell_int ha z).mul_const _)
    intro r hr hl hu
    have he := (closedBall_subset_closedBall hu).trans hs
    refine ⟨hi r hr he,circleIntegrable_const _ _ _,?_⟩
    rw [circleAverage_const]
    linarith [h r hr he,mul_le_mul_of_nonneg_left hl hε.le]
  rw [mean_const ha] at H
  linarith [mul_pos hε ha]

end Radial

end ANNS.OneVariable
