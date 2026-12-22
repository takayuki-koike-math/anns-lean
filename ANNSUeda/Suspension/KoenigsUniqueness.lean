module

public import ANNSUeda.Suspension.KoenigsInverse

/-! # ANNS IV.7. III.3.10(i). Uniqueness of the normalized linearizing germ in the convention of (251). -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

namespace Koenigs

open Metric
variable {f : ℂ → ℂ} {d z : ℂ}

variable {H h : ℂ → ℂ}

theorem rigidity_small (ha : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (h1 : deriv H 0 = 1)
    (hn : d ≠ 0) (hs : ‖d‖ < 1)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), H (d*w) = d * H w) : H =ᶠ[𝓝 0] id := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with w hw
  have hi : ∀ n : ℕ,H (d^n*w) = d^n * H w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hb : d^n*w ∈ ball 0 r := by
        rw [mem_ball_zero_iff,norm_mul,norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs.le)).trans_lt
          (mem_ball_zero_iff.mp hw)
      rw [pow_succ',mul_assoc,h hb,ih,mul_assoc]
  have t : Tendsto (fun n : ℕ => d^n*w) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs).mul_const w
  have k : Tendsto (fun n : ℕ => w * dslope H 0 (d^n*w)) atTop (𝓝 w) := by
    have e := (((ha.dslope 0).continuousAt.tendsto).comp t).const_mul w
    simpa only [comp_def,dslope_same,h1,mul_one] using e
  apply tendsto_nhds_unique _ k
  have e : (fun n : ℕ => w * dslope H 0 (d^n*w)) = fun _ => H w := by
    funext n
    apply mul_left_cancel₀ (pow_ne_zero n hn)
    rw [← mul_assoc,Jet.slope,hi,h0,sub_zero]
  rw [e]
  exact tendsto_const_nhds

theorem rigidity (ha : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (h1 : deriv H 0 = 1)
    (hn : d ≠ 0) (hs : ‖d‖ ≠ 1)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), H (d*w) = d * H w) : H =ᶠ[𝓝 0] id := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact rigidity_small ha h0 h1 hn h he
  have t : Tendsto (fun w : ℂ => d⁻¹ * w) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id (α := ℂ) (x := 𝓝 0)).const_mul d⁻¹
  apply rigidity_small ha h0 h1 (inv_ne_zero hn) (by rw [norm_inv];exact inv_lt_one_of_one_lt₀ h)
  filter_upwards [t.eventually he] with w hw
  rw [mul_inv_cancel_left₀ hn] at hw
  rw [hw,inv_mul_cancel_left₀ hn]

theorem Schroeder.unique {b : Germ} (s : Schroeder f d b) (hn : d ≠ 0)
    (hs : ‖d‖ ≠ 1) (u : Linearizing f d h) : h =ᶠ[𝓝 0] b.e.symm := by
  have t : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [u.zero] using u.analytic.continuousAt.tendsto
  have hb : AnalyticAt ℂ b.e (h 0) := by rw [u.zero];exact b.regular _ b.zero
  have he : b.e ∘ h =ᶠ[𝓝 0] id := by
    refine rigidity (hb.comp u.analytic) (by simp [u.zero,b.fixed]) ?_ hn hs ?_
    · rw [deriv_comp _ hb.differentiableAt u.analytic.differentiableAt,u.zero,u.first,
        show deriv b.e 0 = 1 from s.1,mul_one]
    · filter_upwards [t.eventually s.2,u.equation] with w hw hq
      simp only [comp_apply,← hq,hw]
  filter_upwards [he,t (b.e.open_source.mem_nhds b.zero)] with w hw hp
  change b.e (h w) = w at hw
  exact (b.e.left_inv hp).symm.trans (congrArg b.e.symm hw)

end Koenigs

end
end ANNS.ChapterIV.Suspension
