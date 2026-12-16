module

public import Oka.Family
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! A Cauchy formula on lines with a locally bounded singular set cut out by one analytic function. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex

def fill (f : ℂ → ℂ) (t : ℂ) := limUnder (𝓝[≠] t) f

theorem fill_eq {f : ℂ → ℂ} {t : ℂ} (h : ContinuousAt f t) : fill f t = f t :=
  (h.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem fill_analytic {f : ℂ → ℂ} {t : ℂ} {M : ℝ}
    (h : ∀ᶠ w in 𝓝[≠] t, AnalyticAt ℂ f w ∧ ‖f w‖ ≤ M) : AnalyticAt ℂ (fill f) t := by
  have hd := h.mono fun _ hw => hw.1.differentiableAt
  have ht := tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd
    (isBoundedUnder_of_eventually_le (a := M + ‖f t‖) (h.mono (fun w hw =>
      (norm_sub_le _ _).trans (add_le_add_left hw.2 _))))
  have he : fill f =ᶠ[𝓝[≠] t] f := h.mono (fun _ hw => fill_eq hw.1.continuousAt)
  apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [h] with w hw
    exact hw.1.differentiableAt.congr_of_eventuallyEq
      (hw.1.eventually_analyticAt.mono (fun _ hu => fill_eq hu.continuousAt))
  · intro s hs
    have hh := eventually_nhdsWithin_iff.mp
      ((ht.congr' he.symm).eventually (show ∀ᶠ u in 𝓝 (fill f t), u ∈ s from hs))
    change ∀ᶠ w in 𝓝 t, fill f w ∈ s
    filter_upwards [hh] with w hw
    by_cases hwt : w = t
    · subst w; exact mem_of_mem_nhds hs
    exact hw hwt

theorem cauchy_off_zeros {d f : ℂ → ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hd : AnalyticOnNhd ℂ d (ball 0 R)) (h0 : d 0 ≠ 0)
    (hS : ∀ t ∈ sphere (0 : ℂ) r, d t ≠ 0)
    (hf : ∀ t ∈ ball (0 : ℂ) R, d t ≠ 0 → AnalyticAt ℂ f t ∧ ‖f t‖ ≤ M) :
    (∮ t in C(0, r), (t - 0)⁻¹ • f t) = (2 * (Real.pi : ℂ) * I) • f 0 := by
  have hB : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have ha : AnalyticOnNhd ℂ (fill f) (ball 0 R) := by
    intro t ht
    have hne := (hd t ht).eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun e =>
      h0 (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected ht e (mem_ball_self (hr.trans hrR))))
    apply fill_analytic (M := M)
    filter_upwards [hne, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with w hw hw'
    exact hf _ hw' hw
  have he : (∮ t in C(0, r), (t - 0)⁻¹ • f t) = ∮ t in C(0, r), (t - 0)⁻¹ • fill f t := by
    apply circleIntegral.integral_congr hr.le
    intro t ht
    dsimp only
    rw [fill_eq (hf t (hB (sphere_subset_closedBall ht)) (hS t ht)).1.continuousAt]
  rw [he, circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (f := fill f) countable_empty (mem_ball_self hr) (ha.continuousOn.mono hB)
    (fun x hx => (ha _ (hB (ball_subset_closedBall hx.1))).differentiableAt),
    fill_eq (hf 0 (mem_ball_self (hr.trans hrR)) h0).1.continuousAt]

end Oka.Extension
