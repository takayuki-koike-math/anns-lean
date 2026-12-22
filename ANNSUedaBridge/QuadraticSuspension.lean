module

public import ANNSUedaBridge.ReturnSuspension

/-! # ANNS IV.7 and V.4.6. The quadratic return at multiplier −1 has type two. -/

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
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterV


def quadratic (b : ℂ) (z : ℂ) := -z + b*z^2

theorem quadratic_regular (b : ℂ) : AnalyticAt ℂ (quadratic b) 0 :=
  analyticAt_id.neg.add (analyticAt_const.mul (analyticAt_id.pow 2))

theorem quadratic_mult (b : ℂ) : deriv (quadratic b) 0 = -1 := by
  have h := (hasDerivAt_id' (0:ℂ)).neg.add (((hasDerivAt_id' (0:ℂ)).pow 2).const_mul b)
  simp only [Nat.succ_sub_one,zero_pow one_ne_zero,mul_zero,zero_mul,add_zero] at h
  exact h.deriv

theorem quadratic_return (b z : ℂ) :
    (quadratic b)^[2] z = z + z^(2+1) * (-2 * b^2 + b^3*z) := by
  rw [iterate_succ_apply,iterate_one]
  unfold quadratic
  ring

/-- The original germ has a quadratic term but its first return
differs from the identity in degree three. In particular the Ueda
potential with smooth normalized coefficient has exponent four. -/
theorem suspension_309_quadratic {a b : ℂ} (ha : 1 < ‖a‖) (hb : b ≠ 0) :
    ∃ S : Data,Marked S a (quadratic b) ∧ S.UedaAt 2 ∧
      NormalPower S.smooth S.compact 2 ∧ ¬ NormalPower S.smooth S.compact 1 ∧
      S.returnOrder 2 = ↑(3:ℕ) ∧ exponent S.smooth S.compact = 2 := by
  have h : deriv (quadratic b) 0 ^ 2 = 1 := by rw [quadratic_mult];norm_num
  have h0 : -2*b^2 + b^3*0 ≠ 0 := by simp [hb]
  obtain ⟨S,r,hu,_,hn⟩ := suspension_309_expansion (a := a) (n := 2)
    (H := fun z => -2*b^2+b^3*z) ha (quadratic_regular b) (by simp [quadratic])
    (by decide : 0 < 2) h (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    h0 (Eventually.of_forall (quadratic_return b))
  have e : S.μ = -1 := by change deriv S.f 0 = _;rw [r.fiber,quadratic_mult]
  have hm : S.μ^2 = 1 := by rw [e];norm_num
  have h1 := S.root_unit (by decide : 0 < 2) hm
  refine ⟨S,r,hu,hn,?_,(S.ueda_iff_order (by decide) hm 2).mp hu,?_⟩
  · rw [S.power_iff h1,e,pow_one]
    norm_num
  · rw [S.exponent_eq h1,e]
    simp [orderOf_neg_one,ringChar.eq_zero]

end
end ANNS.ChapterIV.Suspension
