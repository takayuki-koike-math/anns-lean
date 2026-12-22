module

public import ANNSUedaBridge.CollarCenter

/-! # ANNS III.3.12. A ray of identities accumulating at the fixed point. -/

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
variable {Y : ℝ} {Q : ℂ → ℂ}


def axis (η y : ℝ) := child η (point y 0)

theorem axis_limit (p : ScaleOK η) :
    Tendsto (axis η) atTop (𝓝[≠] (0:ℂ)) := by
  have h : Tendsto (fun y => point y 0) atTop topEnd := by
    rw [topEnd,tendsto_comap_iff]
    simpa [comp_def] using! (tendsto_id (α := ℝ))
  have e := (deck_top zero_lt_one).mpr h
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun y => child_ne p.pos _⟩
  unfold axis
  simpa only [child_deck,comp_def,mul_zero] using! e.const_mul (η:ℂ)

theorem Bridge.axis_action (d : Bridge η A r G F J H) (h : height A r+1 < y) :
    G (axis η y) * centered η A J H (G (axis η y)) =
      rot A * (axis η y * centered η A J H (axis η y)) := by
  have a : Upper A r (point y 0) :=
    ⟨by rw [point_re];norm_num,by rw [point_re];linarith [d.scale.long],by rw [point_im];linarith⟩
  have e := d.data.action (point y 0) (by rw [point_im];linarith [d.scale.height_ge])
  have u := shift_upper d.data.collar (w := point y 0) (r := r)
    (by rwa [point_im]) (point_re _ _)
  have t := d.centered_eq u
  rw [e] at t
  unfold axis
  rw [t,d.centered_eq a]
  exact d.lift_action a u (point_re _ _)

theorem Bridge.centered_action (d : Bridge η A r G F J H) :
    ∀ᶠ z in 𝓝 (0:ℂ), G z * centered η A J H (G z) =
      rot A * (z * centered η A J H z) := by
  have hg := d.data.germ.1 0 (mem_closedBall_self (by norm_num))
  have hc := d.centered_reg.1 0 (mem_ball_self (opening_pos d.data.size _))
  have he : AnalyticAt ℂ (fun z => G z * centered η A J H (G z)) 0 :=
    hg.mul ((show AnalyticAt ℂ (centered η A J H) (G 0) by rwa [d.data.germ.2.1]).comp hg)
  have hv : AnalyticAt ℂ (fun z => rot A * (z * centered η A J H z)) 0 :=
    analyticAt_const.mul (analyticAt_id.mul hc)
  apply (he.frequently_eq_iff_eventually_eq hv).mp
  intro e
  obtain ⟨y,h,t⟩ := ((eventually_gt_atTop (height A r+1)).and
    ((axis_limit d.data.size).eventually e)).exists
  exact t (d.axis_action h)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
