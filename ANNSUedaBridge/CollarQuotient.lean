module

public import ANNSUedaBridge.CollarChild

/-! # ANNS III.3.12. The normalized lift takes values in a single logarithm chart. -/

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


structure ScaleOK (η : ℝ) : Prop where
  pos : 0 < η
  small : η * Real.exp 24 ≤ 1/8

theorem ScaleOK.le (p : ScaleOK η) : η ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 24)) p.pos.le
  linarith [p.small]

theorem ScaleOK.estimate (p : ScaleOK η) (d : BoundedGerm (rot A) G) (hz : -3 ≤ z.im) :
    AnalyticAt ℂ (quotient η A G) z ∧
    ‖quotient η A G z - 1‖ ≤ 4 * ‖child η z‖ ∧ ‖quotient η A G z - 1‖ ≤ 1/2 := by
  have hb := (child_bounds p.pos hz).1.trans p.small
  have he : ‖child η z‖ < 1 := by linarith
  have hs := unit_slope d he
  have hm : rot A ≠ 0 := norm_ne_zero_iff.mp (by rw [rot_norm]; norm_num)
  have h : ‖quotient η A G z - 1‖ ≤ 4 * ‖child η z‖ := by
    rw [quotient,div_sub_one hm,norm_div,rot_norm,div_one]
    exact hs
  exact ⟨(((d.1 _ (mem_closedBall_zero_iff.mpr he.le)).dslope 0).comp
    (child_reg η z)).div_const,h,by linarith⟩

theorem ScaleOK.decay (p : ScaleOK η) (d : BoundedGerm (rot A) G) :
    Decay (6*(η*Real.exp 24)) 3 (liftError η A G) := by
  constructor
  · intro z hz
    obtain ⟨h,_,he⟩ := p.estimate d hz
    exact ((analyticAt_clog (log_domain he)).comp h).div_const
  intro z hz
  obtain ⟨_,h,b⟩ := p.estimate d hz
  rw [liftError,norm_div,norm_neg]
  refine (div_le_self (norm_nonneg _) scale_ge).trans ?_
  linarith only [(child_bounds p.pos hz).2,h,log_estimate b]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
