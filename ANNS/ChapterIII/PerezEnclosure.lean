module

public import ANNS.ChapterIII.PerezEllipse

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Set Filter Metric MeasureTheory Function
open scoped Topology Real ComplexConjugate

namespace ANNS.ChapterIII.Dynamics.Perez.Area

variable {B : ℂ → ℂ} {ρ : ℝ}

theorem center_diff (hB : DifferentiableOn ℂ B (ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    DifferentiableAt ℂ (fun u : ℂ => u + (B u⁻¹ - B 0)) z := by
  have hi : z⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball,dist_zero_right,norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hn := norm_pos_iff.mp (zero_lt_one.trans hz)
  exact differentiableAt_id.add (((hB.differentiableAt (isOpen_ball.mem_nhds hi)).comp z
    (differentiableAt_id.inv hn)).sub_const _)

/-- Fix the inner radius. One bound for the second divided difference suffices
for the area comparison at every sufficiently large outer radius. -/
theorem center_enclosure (hB : DifferentiableOn ℂ B (ball 0 1)) (hρ : 1 < ρ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ R : ℝ in atTop,
    ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R →
    ‖shear (deriv B 0 / (R:ℂ)^2) (z + (B z⁻¹ - B 0))‖ ≤ R + E/R^2 := by
  have hρp := zero_lt_one.trans hρ
  have hs : closedBall (0:ℂ) ρ⁻¹ ⊆ ball (0:ℂ) 1 :=
    closedBall_subset_ball (inv_lt_one_of_one_lt₀ hρ)
  have hs₀ : (0:ℂ) ∈ closedBall (0:ℂ) ρ⁻¹ := mem_closedBall_self (by positivity)
  have hb := ball_mem_nhds (0:ℂ) (show (0:ℝ)<1 from zero_lt_one)
  have hd := (Complex.differentiableOn_dslope hb).mpr
    ((Complex.differentiableOn_dslope hb).mpr hB)
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) ρ⁻¹).exists_bound_of_continuousOn
    (hd.continuousOn.mono hs)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) ρ⁻¹).exists_bound_of_continuousOn
    ((hB.continuousOn.sub continuousOn_const).mono hs :
      ContinuousOn (fun t => B t - B 0) _)
  have hDp := (norm_nonneg _).trans (hD 0 hs₀)
  have hMp := (norm_nonneg _).trans (hM 0 hs₀)
  refine ⟨D + ‖deriv B 0‖ * M, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*‖deriv B 0‖ + 2*D)] with R hl z hz hR
  have hi : z⁻¹ ∈ closedBall (0:ℂ) ρ⁻¹ := by
    rw [mem_closedBall,dist_zero_right,norm_inv]
    gcongr
  refine shear_bound (hρ.trans_le hz) hR hDp hl ?_ (hD _ hi) (hM _ hi)
  have h₁ := sub_smul_dslope B 0 z⁻¹
  have h₂ := sub_smul_dslope (dslope B 0) 0 z⁻¹
  rw [sub_zero,smul_eq_mul] at h₁
  rw [sub_zero,smul_eq_mul,dslope_same] at h₂
  rw [← h₁,show dslope B 0 z⁻¹ =
    z⁻¹ * dslope (dslope B 0) 0 z⁻¹ + deriv B 0 from (eq_sub_iff_add_eq.mp h₂).symm]
  ring

end ANNS.ChapterIII.Dynamics.Perez.Area
