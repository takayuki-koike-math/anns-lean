module

public import ANNSUedaBridge.StabilitySummable

/-! # ANNS III.3.11. From a majorant to the image of the normalized linearizer. -/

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
namespace Stability
open SiegelMajorant Brjuno
variable {e : ℕ → ℝ} {K : ℝ} {i j k n N : ℕ}

open Schroeder
variable {r t s ε δ : ℝ} {b a : ℕ → ℂ} {f g : ℂ → ℂ} {μ : ℂ} {p : Series}

theorem series_sum {p : Series} {z : ℂ} {R : ENNReal}
    (h : HasFPowerSeriesOnBall f p 0 R) (hz : z ∈ eball (0:ℂ) R) :
    HasSum (fun n => z^n * p.coeff n) (f z) := by
  simpa only [sub_zero,FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h.hasSum_sub hz

theorem from_recursion (hf : HasFPowerSeriesAt f p 0) (hz : f 0 = 0)
    (hm : deriv f 0 = μ) (hr : 0 < r) (h : Recursion p.coeff μ b)
    (u : Summable (fun j => ‖b j‖ * r ^ j))
    (w : (∑' j, ‖b j‖ * r ^ j) ≤ s) :
    ∃ g, Linearizing f μ g ∧ AnalyticOnNhd ℂ g (ball 0 r) ∧
      ∀ z ∈ ball (0:ℂ) r, ‖g z‖ ≤ s := by
  have v : ENNReal.ofReal r ≤ (expansion b).radius := by
    rw [ENNReal.ofReal]
    apply (expansion b).le_radius_of_summable
    simpa only [expansion,FormalMultilinearSeries.ofScalars_norm,
      Real.coe_toNNReal _ hr.le] using u
  have d := ENNReal.ofReal_pos.mpr hr
  have a := ((expansion b).hasFPowerSeriesOnBall (d.trans_le v)).mono d v
  refine ⟨_,(analytic_iff hf hz hm a.hasFPowerSeriesAt).mpr (by rw [expansion_coeff];exact h),
    by simpa only [eball_ofReal] using a.analyticOnNhd,?_⟩
  intro z hy
  have c := series_sum a (by rwa [eball_ofReal] : z ∈ eball (0:ℂ) (ENNReal.ofReal r))
  rw [expansion_coeff] at c
  refine (c.norm_le_of_bounded u.hasSum ?_).trans w
  intro j
  rw [norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hy).le _) (norm_nonneg _)

end Stability
end
end ANNS.ChapterIII.Dynamics
