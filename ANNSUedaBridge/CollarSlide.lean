module

public import ANNSUedaBridge.CollarSteps

/-! # ANNS III.3.12. The inverse translation is holomorphic across the change of chart. -/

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


theorem Buffer.backstep_eq (d : Buffer J (z-1)) (e : J w = J z - 1) :
    backstep J z = w := by
  rw [backstep,← e]
  apply d.undo
  rw [e,dist_eq_norm,sub_sub_sub_cancel_right]
  exact (d.near z).trans_lt (by norm_num)

theorem Collar.slide_eq (d : Collar A F J) (hp : Periodic F 1) (a : Allowed A z)
    (hw : -1/16 < w.re) (he : J w = J z - 1) : slide A F J z = w := by
  rw [slide]
  split
  next hy =>
    apply (d.high_step a hy).1.backstep_eq
    rw [d.second_right hw,d.second_right (by linarith [a.1] : -1/16 < z.re),
      he,transition_one hp]
    abel
  next hy =>
    obtain ⟨hl,hr⟩ := a.2.2.resolve_left hy
    exact (d.middle_step hl hr).1.backstep_eq he

theorem Collar.slide_middle (d : Collar A F J) (hp : Periodic F 1) (hl : 3 < z.re)
    (hr : z.re-A < -3) : slide A F J z = backstep J z := by
  have h := (d.middle_step hl hr).1.step
  have t := (abs_le.mp ((abs_re_le_norm _).trans h.2.1)).1
  simp only [sub_re,one_re] at t
  exact d.slide_eq hp ⟨by linarith,by linarith,.inr ⟨hl,hr⟩⟩ (by linarith) h.1

theorem Collar.slide_regular (d : Collar A F J) (hp : Periodic F 1) (a : Allowed A z) :
    DifferentiableAt ℂ (slide A F J) z := by
  rcases a.2.2 with hy|⟨hl,hr⟩
  · obtain ⟨h,t⟩ := d.high_step a hy
    apply (h.step_reg t).congr_of_eventuallyEq
    filter_upwards [continuous_im.abs.continuousAt.eventually (lt_mem_nhds hy)] with w hw
    exact ite_eq_left hw
  obtain ⟨h,t⟩ := d.middle_step hl hr
  apply (h.step_reg t).congr_of_eventuallyEq
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hl),
    (continuous_re.sub continuous_const).continuousAt.eventually (gt_mem_nhds hr)] with w u v
  exact d.slide_middle hp u v

end Renormalization
end
end ANNS.ChapterIII.Dynamics
