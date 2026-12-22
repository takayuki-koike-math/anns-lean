module

public import ANNSUedaBridge.AnnularSuspension
public import ANNSUeda.Suspension.Resonance

/-! # ANNS IV.7 and V.4.6. Return order and the normalized Ueda functions, for a prescribed annulus and germ. -/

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
variable (S : Data) {n q : ℕ}

theorem ueda_iff_order (hq : 0 < q) (hm : S.μ^q = 1) (n : ℕ) :
    S.UedaAt n ↔ S.returnOrder q = ↑(n+1) :=
  ⟨fun h => (S.exact_iff_return hq hm n).mp h.finite,
    fun h => S.ueda_of_finite ((S.exact_iff_return hq hm n).mpr h)⟩

theorem ueda_iff_nontrivial (hq : 0 < q) (hm : S.μ^q = 1) :
    (∃! n,S.UedaAt n) ↔ ¬ S.comparison.TrivialNear S.center := by
  have ht : IsOfFinOrder S.μ := isOfFinOrder_iff_pow_eq_one.mpr ⟨q,hq,hm⟩
  rw [S.ueda_iff_nonperiodic ht,← S.finite_iff_nonperiodic ht,S.finite_iff_nontrivial hq hm]

theorem ueda_resonant (hq : 0 < q) (hm : S.μ^q = 1) (hr : S.μ^n = 1)
    {H : ℂ → ℂ} (ha : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0)
    (h : ∀ᶠ w in 𝓝 (0:ℂ),S.f w = S.μ*w + w^(n+1)*H w) :
    S.UedaAt n :=
  S.ueda_of_finite (S.exact_resonance hq hm hr ha h0 h)

end Data

/-- The holomorphic data in (309), including the exact Ueda type and
both theorems of V.4.6. The least return exponent need not be supplied. -/
theorem suspension_309_order {a : ℂ} (ha : 1 < ‖a‖) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) {q : ℕ} (hq : 0 < q)
    (hd : deriv f 0 ^ q = 1) {n : ℕ}
    (he : analyticOrderAt (fun w => f^[q] w - w) (0:ℂ) = ↑(n+1)) :
    ∃ S : Data,Marked S a f ∧ S.UedaAt n ∧ exponent S.smooth S.compact = orderOf (deriv f 0) ∧
      (orderOf (deriv f 0) ∣ n) ∧ NormalPower S.smooth S.compact n ∧
      ¬ S.Tubular ∧ ¬ S.comparison.TrivialNear S.center := by
  have hh : deriv f 0 ≠ 0 := by
    intro h
    rw [h,zero_pow hq.ne'] at hd
    exact zero_ne_one hd
  obtain ⟨S,r⟩ := suspension_309 ha hf hz hh
  have ed : S.μ = deriv f 0 := congrArg (fun g : ℂ → ℂ => deriv g 0) r.fiber
  have em : S.μ^q = 1 := by rwa [ed]
  have eo : S.returnOrder q = ↑(n+1) := by rw [Data.returnOrder,r.fiber];exact he
  have hu := (S.ueda_iff_order hq em n).mpr eo
  obtain ⟨he',hn⟩ := S.finite_exponent hq em hu.finite
  have ht : ¬ S.Tubular := fun h => hu.finite.not_infinite ((S.infinite_iff_return hq em).mpr
    ((S.return_iff_tubular hq em).mpr h))
  refine ⟨S,r,hu,?_,?_,hn,ht,fun h => ht (S.proposition_4_7_2.2.mpr h)⟩
  · rw [S.exponent_eq (S.root_unit hq em),ed]
  · rwa [← ed]

theorem suspension_309_expansion {a : ℂ} (ha : 1 < ‖a‖) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) {q : ℕ} (hq : 0 < q)
    (hd : deriv f 0 ^ q = 1) {n : ℕ} {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), f^[q] w = w + w^(n+1)*H w) :
    ∃ S : Data,Marked S a f ∧ S.UedaAt n ∧ (orderOf (deriv f 0) ∣ n) ∧
      NormalPower S.smooth S.compact n := by
  obtain ⟨G,e⟩ := Germ.represents hf hz (by
    intro h;rw [h,zero_pow hq.ne'] at hd;exact zero_ne_one hd)
  have h : AnalyticAt ℂ (fun w => f^[q] w - w) 0 := by
    rw [← e]
    exact (G.iterate_analytic q).sub analyticAt_id
  have hc : analyticOrderAt (fun w => f^[q] w - w) (0:ℂ) = ↑(n+1) := by
    refine h.analyticOrderAt_eq_natCast.mpr ⟨H,hH,h0,?_⟩
    filter_upwards [he] with w hw
    simp only [hw,add_sub_cancel_left,sub_zero,smul_eq_mul]
  obtain ⟨S,r,hf',_,hd',hn,_⟩ := suspension_309_order ha hf hz hq hd hc
  exact ⟨S,r,hf',hd',hn⟩

end
end ANNS.ChapterIV.Suspension
