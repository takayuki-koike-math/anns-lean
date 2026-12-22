module

public import ANNSUedaBridge.CollarInverse

/-! # ANNS III.3.12. A second choice of lift, agreeing on both sides of the seam. -/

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


theorem Collar.shift_near (d : Collar A F J) (z : ℂ) :
    ‖transition A F z - (z+A)‖ ≤ 1/100000 := by
  rw [transition,add_sub_cancel_left]
  split
  next h =>
    exact (d.decay.bound z (by linarith)).trans (mul_le_of_le_one_right
      (by norm_num) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.le)))
  norm_num

theorem Collar.regular_shift (d : Collar A F J) (hz : z.im ≠ 0) :
    DifferentiableAt ℂ (transition A F) z := by
  rcases lt_or_gt_of_ne hz with h | h
  · refine (differentiableAt_id.add_const (A:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds h)] with w hw
    simp [transition,not_lt.mpr hw.le]
  refine ((differentiableAt_id.add_const (A:ℂ)).add
    (d.decay.reg z (by linarith)).differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h)] with w hw
  simp [transition,hw]

theorem transition_one (h : Periodic F 1) (z : ℂ) (A : ℝ) :
    transition A F (z-1) = transition A F z - 1 := by
  simp only [transition,sub_im,one_im,sub_zero,h.sub_eq]
  abel

def second (A : ℝ) (F J : ℂ → ℂ) (z : ℂ) : ℂ :=
  (if z.re < 0 then J (z+A) else transition A F (J z)) - A

theorem Collar.second_left (d : Collar A F J) (hz : z.re < 1/16) :
    second A F J z = J (z+A) - A := by
  rw [second]
  split
  · rfl
  next h => rw [d.seam z (abs_lt.mpr ⟨by linarith,hz⟩)]

theorem Collar.second_right (d : Collar A F J) (hz : -1/16 < z.re) :
    second A F J z = transition A F (J z) - A := by
  rw [second]
  split
  next h => rw [d.seam z (abs_lt.mpr ⟨by linarith,by linarith⟩)]
  · rfl

theorem Collar.second_near (d : Collar A F J) (z : ℂ) :
    ‖second A F J z - z‖ ≤ 1/10000 := by
  rcases lt_or_ge z.re 0 with h | h
  · rw [d.second_left (by linarith : z.re < 1/16),sub_sub,add_comm (A:ℂ)]
    exact (d.near _).trans (by norm_num)
  rw [d.second_right (by linarith : -1/16 < z.re),sub_sub,add_comm (A:ℂ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J z + A) _).trans ?_
  rw [add_sub_add_right_eq_sub]
  exact (add_le_add (d.shift_near _) (d.near _)).trans (by norm_num)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
