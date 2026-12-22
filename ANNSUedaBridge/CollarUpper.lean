module

public import ANNSUedaBridge.CollarThin

/-! # ANNS III.3.12. A common inverse along the upper strip. -/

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


structure Upper (A r : ℝ) (w : ℂ) : Prop where
  left : -1/64 < w.re
  right : w.re-A < 1/64
  high : height A r < w.im

theorem Upper.neighborhood (p : Upper A r w) : ∀ᶠ z in 𝓝 w, Upper A r z := by
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds p.left),
    (continuous_re.sub continuous_const).continuousAt.eventually (gt_mem_nhds p.right),
    continuous_im.continuousAt.eventually (lt_mem_nhds p.high)] with z u v a
  exact ⟨u,v,a⟩

structure Branch (A r : ℝ) (J : ℂ → ℂ) (w : ℂ) : Prop where
  equation : J (invFun J w) = w
  near : ‖invFun J w-w‖ ≤ 1/10000
  regular : AnalyticAt ℂ (invFun J) w
  strip : Allowed A (invFun J w)
  high : height A r-1 ≤ (invFun J w).im

theorem Upper.inverse (p : Upper A r w) (h : ScaleRange A r) (d : Collar A F J) :
    Branch A r J w := by
  have a := p.left
  have b := p.right
  have c := p.high
  have v := h.height_ge
  have t := d.buffer (by linarith : -1/32 < w.re) (by linarith)
    (.inl (lt_abs.mpr (.inl (by linarith))))
  have e : dist w w < 1/1000 := by norm_num
  have n := t.inv_near e
  obtain ⟨s₁,s₂⟩ := abs_le.mp ((abs_re_le_norm _).trans n)
  have u := (abs_le.mp ((abs_im_le_norm _).trans n)).1
  simp only [sub_re,sub_im] at s₁ s₂ u
  exact ⟨t.back e,n,t.inverse e,⟨by linarith,by linarith,.inl
    (lt_abs.mpr (.inl (by linarith)))⟩,by linarith⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
