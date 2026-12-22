module

public import ANNSUeda.Suspension.FlatJetAverage

/-! # ANNS IV.7. The finite mean conjugates the germ through the order of the first return. -/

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


namespace Germ
variable (G : Germ) {q n : ℕ} {H : ℂ → ℂ}

theorem mean_difference (hm : G.multiplier ^ q = 1) (w : ℂ) :
    G.meanSum q (G.e w) - G.multiplier * G.meanSum q w =
      G.multiplier * ((G.e : ℂ → ℂ)^[q] w - w) := by
  have h := G.mean_succ q w
  rw [meanSum,inv_pow,hm,inv_one,one_mul] at h
  have e := congrArg (G.multiplier * ·) h
  rw [mul_add,mul_inv_cancel_left₀ G.nonzero,mul_add] at e
  linear_combination e

theorem approximate (hq : 0 < q) (hm : G.multiplier ^ q = 1)
    (h : Jet.Contact ((G.e : ℂ → ℂ)^[q]) id n H) :
    ∃ (b : Germ) (L : ℂ → ℂ), b.multiplier = 1 ∧
      Jet.Contact (b.e ∘ G.e) (fun w => G.multiplier * b.e w) n L ∧
      L 0 = (q:ℂ)⁻¹ * (G.multiplier * H 0) := by
  let a := fun w => (q:ℂ)⁻¹ * G.meanSum q w
  have hc : AnalyticAt ℂ a 0 := analyticAt_const.mul (G.mean_analytic q)
  have hd : deriv a 0 = 1 :=
    ((G.mean_deriv q).const_mul (q:ℂ)⁻¹).deriv.trans
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'))
  obtain ⟨b,hb⟩ := Germ.represents hc (by simp [a,G.mean_zero]) (hd.trans_ne one_ne_zero)
  refine ⟨b,fun w => (q:ℂ)⁻¹ * (G.multiplier * H w),
    by unfold multiplier; rw [hb,hd],⟨analyticAt_const.mul (analyticAt_const.mul h.1),?_⟩,rfl⟩
  filter_upwards [h.2] with w hw
  have e := G.mean_difference hm w
  change (G.e : ℂ → ℂ)^[q] w - w = _ at hw
  rw [hw] at e
  rw [comp_apply,hb]
  unfold a
  linear_combination (q:ℂ)⁻¹ * e

end Germ

end
end ANNS.ChapterIV.Suspension
