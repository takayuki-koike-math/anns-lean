module

public import ANNSUedaBridge.CollarGaugeStep

/-! # ANNS III.3.12. At the seam the parent coordinate returns to itself. -/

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


theorem Collar.transition_top (d : Collar A F J) (hz : 0 < z.im) :
    ‖F z‖ ≤ 1/100000 :=
  (d.decay.bound z (by linarith)).trans (mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (by linarith)))

theorem shift_upper (d : Collar A F J)
    (h : height A r+1 < w.im) (hx : w.re = 0) : Upper A r (transition A F w) := by
  have b := d.shift_near w
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((abs_re_le_norm _).trans b)
  have t := (abs_le.mp ((abs_im_le_norm _).trans b)).1
  simp only [sub_re,add_re,ofReal_re,sub_im,add_im,ofReal_im,add_zero] at h₁ h₂ t
  constructor <;> linarith [d.long]

theorem Upper.seam (p : Upper A r w) (h : ScaleRange A r) (d : Collar A F J)
    (u : Upper A r (transition A F w)) (hx : w.re = 0) :
    invFun J (transition A F w) = invFun J w + A := by
  have e := p.inverse h d
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((abs_re_le_norm _).trans e.near)
  rw [sub_re] at h₁ h₂
  have t : J (invFun J w + A) = transition A F w := by
    rw [d.seam _ (abs_lt.mpr ⟨by linarith,by linarith⟩),e.equation]
  have b := d.buffer (z := transition A F w) (by linarith [u.left])
    (by linarith [u.right]) (.inl (lt_abs.mpr (.inl (by linarith [u.high,h.height_ge]))))
  rw [← t]
  exact b.undo (by rw [t,dist_self]; norm_num)

theorem Bridge.pull_seam (d : Bridge η A r G F J H) (p : Upper A r w)
    (u : Upper A r (transition A F w)) (hx : w.re = 0) :
    pull A J H (transition A F w) = pull A J H w := by
  rw [pull,pull,p.seam d.scale d.data.collar u hx,project,project,deck_period d.scale.base _]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
