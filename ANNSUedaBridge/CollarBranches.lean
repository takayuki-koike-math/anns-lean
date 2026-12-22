module

public import ANNSUedaBridge.CollarSecond

/-! # ANNS III.3.12. Holomorphic lifts in the two copies. -/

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


theorem Collar.im (d : Collar A F J) (z : ℂ) : |(J z).im-z.im| ≤ 1/100000 := by
  simpa only [sub_im] using (abs_im_le_norm _).trans (d.near z)

theorem Collar.re (d : Collar A F J) (z : ℂ) : |(J z).re-z.re| ≤ 1/100000 := by
  simpa only [sub_re] using (abs_re_le_norm _).trans (d.near z)

theorem Collar.second_reg (d : Collar A F J) (hl : -1/16 < z.re+A)
    (hr : z.re-A < 1/16) (hy : 2 < |z.im|) :
    DifferentiableAt ℂ (second A F J) z := by
  have e : 2 < z.im ∨ z.im < -2 ∨ z.re-A < -1 := by
    rcases lt_abs.mp hy with h|h
    · exact .inl h
    · exact .inr (.inl (by linarith))
  rcases lt_or_ge z.re 0 with h|h
  · have t := d.reg (z+A) (by simpa) (by simp only [add_re,ofReal_re]; linarith)
      (by simp only [add_im,ofReal_im,add_zero,add_re,ofReal_re]; rcases lt_abs.mp hy with t|t; exact Or.inl t; exact Or.inr (Or.inl (by linarith)))
    refine ((t.comp z (differentiableAt_id.add_const _)).sub_const (A:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds
      (show z.re < 1/16 by linarith))] with w hw
    exact d.second_left hw
  have h' : -1/16 < z.re := by linarith
  have hn : (J z).im ≠ 0 := by
    obtain ⟨a,b⟩ := abs_le.mp (d.im z)
    rcases lt_abs.mp hy with u|u <;> intro v <;> linarith
  have t := (d.regular_shift hn).comp z (d.reg z h' hr e)
  refine (t.sub_const (A:ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h')] with w hw
  exact d.second_right hw

end Renormalization
end
end ANNS.ChapterIII.Dynamics
