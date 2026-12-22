module

public import ANNSUedaBridge.DynamicsMultiplier

/-! # ANNS III.3.7. Uniform attraction near a fixed point and the inverse branch at a repelling point -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


variable {q : ℝ} {U : Set ℂ}

/-- The radius can be chosen inside any given germ neighbourhood. -/
theorem contraction_disc (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hq : ‖deriv f 0‖ < q) (u : U ∈ 𝓝 (0:ℂ)) :
    ∃ r : ℝ, 0 < r ∧ ball (0:ℂ) r ⊆ U ∧ AnalyticOnNhd ℂ f (ball 0 r) ∧
      ∀ z ∈ ball 0 r, ‖f z‖ ≤ q * ‖z‖ := by
  have h := (ha.dslope 0).continuousAt.norm.eventually
    (gt_mem_nhds (show ‖dslope f 0 0‖ < q by rwa [dslope_same]))
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ((ha.eventually_analyticAt.and h).and u)
  refine ⟨r,hr,fun _ hz => (he hz).2,fun _ hz => (he hz).1.1,?_⟩
  intro z hz
  have a : ‖dslope f 0 z‖ < q := (he hz).1.2
  have e := Jet.slope f z
  rw [h0,sub_zero] at e
  rw [← e,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right a.le (norm_nonneg _)

theorem iterates_small (hq : 0 ≤ q) (h1 : q < 1) {r : ℝ}
    (s : ∀ z ∈ ball (0:ℂ) r, ‖f z‖ ≤ q * ‖z‖) (hz : z ∈ ball (0:ℂ) r) (n : ℕ) :
    f^[n] z ∈ ball 0 r ∧ ‖f^[n] z‖ ≤ q^n * ‖z‖ := by
  induction n with
  | zero => exact ⟨hz, by simp⟩
  | succ n ih =>
    rw [iterate_succ',comp_apply]
    have hs := s _ ih.1
    refine ⟨mem_ball_zero_iff.mpr ((hs.trans (mul_le_of_le_one_left
      (norm_nonneg _) h1.le)).trans_lt (mem_ball_zero_iff.mp ih.1)),?_⟩
    rw [pow_succ',mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left ih.2 hq)

theorem attracted (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hs : Attracting f) :
    ∀ᶠ z in 𝓝 (0:ℂ), Tendsto (fun n : ℕ => f^[n] z) atTop (𝓝 0) := by
  obtain ⟨q,hq,h1⟩ := exists_between hs
  obtain ⟨r,hr,_,_,s⟩ := contraction_disc ha h0 hq univ_mem
  have h := (norm_nonneg _).trans hq.le
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
  refine squeeze_zero_norm (fun n => (iterates_small h h1 s hz n).2) ?_
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one h h1).mul_const ‖z‖

theorem inverse_attracted (b : Germ) (hr : Repelling b.e) :
    ∀ᶠ z in 𝓝 (0:ℂ), Tendsto (fun n : ℕ => (b.e.symm : ℂ → ℂ)^[n] z) atTop (𝓝 0) := by
  apply attracted (b.inverse _ b.target) b.symm_zero
  unfold Attracting multiplier
  rw [Koenigs.inverse_derivative,norm_inv]
  exact inv_lt_one_of_one_lt₀ hr

end
end ANNS.ChapterIII.Dynamics
