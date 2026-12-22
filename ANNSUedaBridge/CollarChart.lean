module

public import ANNSUedaBridge.CollarLift

/-! # ANNS III.3.12. A radius measured in the dynamical plane. -/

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
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


/-- An inverse Schröder coordinate, with a uniform distortion bound.
The functional equation is imposed only as an equality of germs. -/
structure InverseChart (μ : ℂ) (r : ℝ) (G H : ℂ → ℂ) : Prop where
  reg : AnalyticOnNhd ℂ H (ball 0 r)
  zero : H 0 = 0
  first : deriv H 0 = 1
  close : ∀ z, ‖z‖ < r → ‖dslope H 0 z-1‖ ≤ 1/8
  functional : ∀ᶠ z in 𝓝 (0:ℂ), H (G z) = μ * H z

structure Good (μ : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  chart : ∀ G : ℂ → ℂ, BoundedGerm μ G → ∃ H, InverseChart μ r G H

theorem InverseChart.no_zero (d : InverseChart μ r G H) (h : ‖z‖ < r) (e : z ≠ 0) :
    H z ≠ 0 := by
  have b : dslope H 0 z ≠ 0 := by
    intro he
    have t := d.close z h
    rw [he,zero_sub,norm_neg,norm_one] at t
    norm_num at t
  have u := mul_ne_zero e b
  rwa [Jet.slope,d.zero,sub_zero] at u

theorem InverseChart.equation (d : InverseChart μ r G H) (hr : 0 < r)
    (he : ∀ w : ℂ, ‖w‖ < r/2 → AnalyticAt ℂ G w ∧ ‖G w‖ ≤ 2*‖w‖)
    (h : ‖z‖ < r/2) : H (G z) = μ * H z := by
  have a : AnalyticOnNhd ℂ (H ∘ G) (ball 0 (r/2)) := by
    intro w hw
    obtain ⟨c,e⟩ := he w (mem_ball_zero_iff.mp hw)
    refine (d.reg _ (mem_ball_zero_iff.mpr ?_)).comp c
    linarith [mem_ball_zero_iff.mp hw]
  have b : AnalyticOnNhd ℂ (fun w => μ*H w) (ball 0 (r/2)) := fun w hw =>
    analyticAt_const.mul (d.reg w (ball_subset_ball (by linarith) hw))
  exact a.eqOn_of_preconnected_of_eventuallyEq b (convex_ball _ _).isPreconnected
    (mem_ball_self (by positivity)) d.functional (mem_ball_zero_iff.mpr h)

theorem Good.shrink (d : Good μ r) (hs : 0 < s) (h : s ≤ r) : Good μ s := by
  refine ⟨hs,h.trans d.small,fun g e => ?_⟩
  obtain ⟨H,p⟩ := d.chart g e
  exact ⟨H,p.reg.mono (ball_subset_ball h),p.zero,p.first,
    fun z hz => p.close _ (hz.trans_le h),p.functional⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
