module

public import ANNSUeda.Suspension.ExactType

/-! # ANNS IV.7. Changing the input of a finite transverse jet. -/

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


namespace Jet
variable {F G H v : ℂ → ℂ} {n : ℕ}

theorem precompose (h : Contact F G n H) (ha : AnalyticAt ℂ v 0) (hz : v 0 = 0) :
    ∃ L, Contact (F ∘ v) (G ∘ v) n L ∧ L 0 = deriv v 0 ^ n * H 0 := by
  have t : Tendsto v (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
  refine ⟨fun w => dslope v 0 w ^ n * H (v w),
    ⟨((ha.dslope 0).pow n).mul ((show AnalyticAt ℂ H (v 0) by rw [hz];exact h.1).comp ha),?_⟩,
    by simp only [dslope_same,hz]⟩
  filter_upwards [t.eventually h.2] with w hw
  have hv := slope v w
  rw [hz,sub_zero] at hv
  rw [comp_apply,comp_apply,hw,← mul_assoc,← mul_pow,hv]

theorem same_after (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0)
    (hc : Contact F G (n+1) H) (ha : AnalyticAt ℂ v 0) (hz : v 0 = 0) :
    iteratedDeriv n (F ∘ v) 0 = iteratedDeriv n (G ∘ v) 0 := by
  obtain ⟨L,hh,_⟩ := precompose hc ha hz
  have h : Contact (F ∘ v) (G ∘ v) n (fun w => w * L w) := by
    refine ⟨analyticAt_id.mul hh.1,?_⟩
    filter_upwards [hh.2] with w hw
    rw [hw,pow_succ,mul_assoc]
  have hF := (show AnalyticAt ℂ F (v 0) by rwa [hz]).comp ha
  have hG := (show AnalyticAt ℂ G (v 0) by rwa [hz]).comp ha
  simpa only [zero_mul,mul_zero,sub_eq_zero] using leading hF hG h

end Jet

namespace Germ
variable (b : Germ)

theorem iterate_analytic (n : ℕ) : AnalyticAt ℂ ((b.e : ℂ → ℂ)^[n]) 0 := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ]
    exact (show AnalyticAt ℂ ((b.e : ℂ → ℂ)^[n]) (b.e 0) by rw [b.fixed];exact ih).comp
      (b.regular _ b.zero)

theorem iterate_fixed_zero (n : ℕ) : (b.e : ℂ → ℂ)^[n] 0 = 0 := iterate_fixed b.fixed n

end Germ

end
end ANNS.ChapterIV.Suspension
