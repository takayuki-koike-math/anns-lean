module

public import ANNS.ChapterI.ContinuationGerms
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # I.8.65. Uniqueness from a bound on the full first derivative. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.UniqueContinuation

open Filter Topology Metric
open scoped ContDiff
variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] {f : E → F}

theorem zero_near {x : E} (hx : f x=0) {K : ℝ} (hk : 0 < K)
    (hb : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ K*‖f y‖) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hb (ball_mem_nhds x (inv_pos.mpr hk)))
  let s := closedBall x r
  have hd (y) (hy : y ∈ s) : DifferentiableAt ℝ f y := (hs hy).1.1
  have hc : ContinuousOn f s := fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ hc.norm
  have hmax : ‖f z‖=0 := by
    have ht : ‖z-x‖ < K⁻¹ := mem_ball_iff_norm.mp (hs hz).2
    have he := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd
      (fun y hy ↦ (hs hy).1.2.trans (mul_le_mul_of_nonneg_left (hm hy) hk.le))
      (mem_closedBall_self hr.le) hz
    rw [hx,sub_zero,mul_right_comm] at he
    by_contra hn
    have ht' : K*‖z-x‖ < 1 := by
      exact (mul_lt_mul_of_pos_left ht hk).trans_eq (mul_inv_cancel₀ hk.ne')
    exact (mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) ht').not_ge he
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  exact norm_le_zero_iff.mp ((hm hy).trans_eq hmax)

theorem first_order {U : Set E} (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ x ∈ U,DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ U,∃ K : ℝ,0 < K ∧ ∀ᶠ y in 𝓝 x,‖fderiv ℝ f y‖ ≤ K*‖f y‖)
    {x : E} (hx : x ∈ U) (h0 : f x=0) : EqOn f 0 U := by
  have hloc (a) (ha : a ∈ U) : ∀ᶠ y in 𝓝[U] a,f a=0 ↔ f y=0 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    by_cases h : f a=0
    · obtain ⟨K,hk,hK⟩ := hb a ha
      have he := zero_near h hk (by
        filter_upwards [ho.mem_nhds ha,hK] with z hz hb' using ⟨hd z hz,hb'⟩)
      exact he.mono (fun _ hy ↦ iff_of_true h hy)
    · exact ((hd a ha).continuousAt.eventually_ne h).mono (fun _ hy ↦ iff_of_false h hy)
  intro y hy
  exact (hc.induction₂ (fun x y ↦ f x=0 ↔ f y=0) hloc
    (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) hx hy).mp h0

end ANNS.UniqueContinuation
