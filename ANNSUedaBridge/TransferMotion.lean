module

public import ANNSUedaBridge.TransferHarnack

/-! # ANNS III.3.12. Uniform lower bound for holomorphic motion avoiding the origin. -/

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
namespace Transfer
variable {X : Type*} [TopologicalSpace X] {U : Set X}
variable {r R δ : ℝ} {a b c z w : ℂ} {g : ℂ → ℂ} {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}


/-- Holomorphic motion of a nonzero point in a disk cannot approach the
origin arbitrarily fast over the concentric half disk. -/
theorem lower_bound (hg : DifferentiableOn ℂ g (ball 0 r))
    (hm : MapsTo g (ball 0 r) (ball 0 R)) (hne : ∀ t ∈ ball 0 r, g t ≠ 0)
    (hr : 0 < r) (ha : ‖a‖ ≤ r/2) (hδ : 0 < δ) (h : δ ≤ ‖g 0‖) :
    δ^3 / R^2 ≤ ‖g a‖ := by
  obtain ⟨L,hL,he⟩ := holomorphic_log hg hr hne
  have hR : 0 < R := (norm_nonneg _).trans_lt
    (mem_ball_zero_iff.mp (hm (mem_ball_self hr)))
  have hp : ∀ t ∈ ball 0 r, 0 < ((Real.log R : ℂ) - L t).re := by
    intro t ht
    rw [Complex.sub_re,Complex.ofReal_re,(he t ht).1,sub_pos]
    exact Real.log_lt_log (norm_pos_iff.mpr (hne t ht)) (mem_ball_zero_iff.mp (hm ht))
  have t := harnack_re (hL.const_sub (Real.log R : ℂ)) hp hr ha
  have h' : a ∈ ball 0 r := mem_ball_zero_iff.mpr (ha.trans_lt (half_lt_self hr))
  simp only [Complex.sub_re,Complex.ofReal_re,(he a h').1,(he 0 (mem_ball_self hr)).1] at t
  apply (Real.log_le_log_iff (by positivity) (norm_pos_iff.mpr (hne a h'))).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  linarith only [t,Real.log_le_log hδ h]

end Transfer
end
end ANNS.ChapterIII.Dynamics
