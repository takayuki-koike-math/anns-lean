module

public import ANNS.ChapterI.AnnularCauchy

/-! # I.9.1. Holomorphic extension of the exterior integral at infinity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
namespace ANNS.AnnularCauchy

variable {a : ℝ} {f : ℂ → ℂ} {w : ℂ}

/-- The minus sign is the orientation of the inner boundary. -/
def exterior (f : ℂ → ℂ) (a : ℝ) (w : ℂ) := if w=0 then 0 else -cauchy f a w⁻¹

theorem exterior_zero (f : ℂ → ℂ) (a : ℝ) : exterior f a 0=0 := by simp [exterior]

theorem kernel_bound {u : ℂ} (hu : ‖u‖=a) (hw : w ≠ 0) (ha : a*‖w‖ < 1/2) :
    ‖(u-w⁻¹)⁻¹‖ ≤ 2*‖w‖ := by
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h := norm_sub_norm_le w⁻¹ u
  rw [norm_inv,hu,norm_sub_rev] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_inv_cancel₀ hp.ne'] at h'
  have hk : 0<‖u-w⁻¹‖ := pos_of_mul_pos_right (by linarith : 0<‖w‖*‖u-w⁻¹‖) hp.le
  rw [norm_inv,inv_le_iff_one_le_mul₀ hk]
  linarith

theorem exterior_continuous_zero (ha : 0<a) (hf : ContinuousOn f (sphere 0 a)) :
    ContinuousAt (exterior f a) 0 := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : ℂ) a).exists_bound_of_continuousOn hf
  let K := max C 0
  have hk : 0 ≤ K := le_max_right _ _
  have H : ∀ᶠ w : ℂ in 𝓝 0, ‖exterior f a w‖ ≤
      ‖(2 * Real.pi * I)⁻¹‖ * (2 * Real.pi * a * (2 * ‖w‖ * K)) := by
    have ho : IsOpen {w : ℂ | a*‖w‖ < 1/2} := isOpen_lt (continuous_const.mul continuous_norm)
      continuous_const
    filter_upwards [ho.mem_nhds (show (0 : ℂ) ∈ _ by simp)] with w hw
    by_cases h : w=0
    · simp [h,exterior_zero]
    simp only [exterior,h,ite_false,norm_neg,cauchy,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply circleIntegral.norm_integral_le_of_norm_le_const ha.le
    intro u hu
    have he : ‖u‖=a := by rwa [mem_sphere,dist_zero_right] at hu
    rw [norm_smul]
    exact mul_le_mul (kernel_bound he h hw) ((hC u hu).trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)
  have hg : Continuous (fun w : ℂ ↦ ‖(2 * Real.pi * I)⁻¹‖ * (2 * Real.pi * a * (2 * ‖w‖ * K))) :=
    by fun_prop
  rw [ContinuousAt,exterior_zero,tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) H
    (by simpa using hg.tendsto 0)

theorem exterior_differentiable (ha : 0<a) (hf : ContinuousOn f (sphere 0 a)) :
    DifferentiableOn ℂ (exterior f a) (ball 0 a⁻¹) := by
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds (0 : ℂ) (inv_pos.mpr ha))).mp
  refine ⟨?_,exterior_continuous_zero ha hf⟩
  intro w hw
  have hn : w ≠ 0 := hw.2
  have hl := hw.1
  rw [mem_ball,dist_zero_right] at hl
  have ht : a<‖w⁻¹‖ := by rw [norm_inv]; exact (lt_inv_comm₀ ha (norm_pos_iff.mpr hn)).mpr hl
  have hc := (cauchy_differentiable ha.le hf ht.ne').comp w (differentiableAt_id.inv hn)
  apply DifferentiableAt.differentiableWithinAt
  apply hc.neg.congr_of_eventuallyEq
  filter_upwards [isOpen_ne_fun continuous_id' continuous_const |>.mem_nhds hn] with z hz
  simp [exterior,show z ≠ 0 from hz]

end ANNS.AnnularCauchy
