module

public import ANNSUeda.Suspension.JetObstruction
public import ANNSUeda.Suspension.FiniteCriterion

/-! # ANNS IV.7. The exact Ueda type of a parabolic suspension, including higher terms. -/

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


open SmoothCurve
namespace Data
variable (S : Data) {n : ℕ} {H : ℂ → ℂ}

theorem tangent_of_contact (hn : 0 < n) (hc : Jet.Contact S.f id (n+1) H) :
    S.μ = 1 := by
  have h : Jet.Contact S.f id 1 (fun w => w^n * H w) := by
    refine ⟨(analyticAt_id.pow _).mul hc.1,?_⟩
    filter_upwards [hc.2] with w hw
    rw [hw,pow_succ,pow_one];ring
  have he := Jet.leading (S.germ.regular _ S.germ.zero) analyticAt_id h
  simpa only [iteratedDeriv_one,(hasDerivAt_id (0:ℂ)).deriv,zero_pow hn.ne',zero_mul,mul_zero,
    sub_eq_zero] using he

/-- If f(w) = w + w^(n+1) H(w) and H(0) ≠ 0, the type is exactly n.
The upper bound rules out *all* systems of order n+1, including after
changing the cover or the first jet. -/
theorem exact_type (hn : 0 < n) (hc : Jet.Contact S.f id (n+1) H) (hH : H 0 ≠ 0) :
    FiniteType S.center n := by
  have hm := S.tangent_of_contact hn hc
  refine ⟨hn,(S.order_of_contact hm hc).attains.exists_order,?_⟩
  intro h
  obtain ⟨L⟩ := S.higher_of_order hm (Nat.succ_pos n) h
  exact hH (L.obstruction hc)

theorem exact_type_of_expansion (hn : 0 < n) (hH : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0)
    (h : ∀ᶠ w in 𝓝 (0:ℂ),S.f w = w + w^(n+1) * H w) :
    FiniteType S.center n := by
  refine S.exact_type (H := H) hn ⟨hH,?_⟩ h0
  filter_upwards [h] with w hw
  rw [hw,id_eq,add_sub_cancel_left]

end Data

theorem tangent_exact (τ : ℂ) (ht : 0 < τ.im) {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    FiniteType (tangentData τ ht a hn).center n := by
  apply Data.exact_type_of_expansion (H := fun _ => a) _ hn analyticAt_const ha
  rw [tangent_value]
  filter_upwards with w
  simp only [tangentMap,mul_comm]

end
end ANNS.ChapterIV.Suspension
