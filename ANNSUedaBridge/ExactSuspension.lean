module

public import ANNSUedaBridge.Suspension
public import ANNSUedaBridge.SuspensionDegree
public import ANNSUeda.Suspension.ExactType

/-! # ANNS IV.7 and V.4.6. Ueda's existence and constancy at the precise order of contact. -/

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


namespace Data
variable (S : Data)

theorem ueda_of_expansion {n : ℕ} {H : ℂ → ℂ} (hn : 0 < n)
    (hH : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0)
    (h : ∀ᶠ w in 𝓝 (0:ℂ),S.f w = w + w^(n+1) * H w) :
    NormalPower S.smooth S.compact 1 ∧ S.UedaAt n := by
  have hc : Jet.Contact S.f id (n+1) H := by
    refine ⟨hH,?_⟩
    filter_upwards [h] with w hw
    rw [hw,id_eq,add_sub_cancel_left]
  have hm : S.μ ^ 1 = 1 := by rw [pow_one,S.tangent_of_contact hn hc]
  exact ⟨S.power (S.root_unit one_pos hm) hm,S.ueda_of_finite (S.exact_type hn hc h0)⟩

theorem ueda_iff_nonperiodic (ht : IsOfFinOrder S.μ) :
    (∃! n, S.UedaAt n) ↔ ¬ S.germ.Periodic := by
  refine ⟨?_,S.ueda_nonperiodic ht⟩
  rintro ⟨m,h,_⟩ hp
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  exact h.finite.2.2 ((S.root_periodic_iff hn e).mp hp m)

end Data

theorem ueda_tangent (τ : ℂ) (ht : 0 < τ.im) {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    (tangentData τ ht a hn).UedaAt n :=
  (tangentData τ ht a hn).ueda_of_finite (tangent_exact τ ht ha hn)

end
end ANNS.ChapterIV.Suspension
