module

public import ANNSUeda.Suspension.ReturnClassification

/-! # ANNS IV.7. The resonant first term and its exact coefficient in each iterate. -/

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
namespace Germ
variable (G : Germ) {n : ℕ} {H : ℂ → ℂ}

theorem resonant_iterate (hr : G.multiplier^n = 1)
    (h : Jet.Contact G.e (fun w => G.multiplier*w) (n+1) H) (q : ℕ) :
    ∃ L, Jet.Contact ((G.e : ℂ → ℂ)^[q]) (fun w => G.multiplier^q*w) (n+1) L ∧
      G.multiplier * L 0 = (q:ℂ) * G.multiplier^q * H 0 := by
  induction q with
  | zero =>
    refine ⟨fun _ => 0,⟨analyticAt_const,?_⟩,by simp⟩
    filter_upwards with w
    simp
  | succ q ih =>
    obtain ⟨L,hL,eL⟩ := ih
    obtain ⟨A,hA,eA⟩ := Jet.precompose h (G.iterate_analytic q) (G.iterate_fixed_zero q)
    rw [(G.iterate_deriv q).deriv,pow_succ,← pow_mul,mul_comm q n,pow_mul,hr,one_pow,one_mul] at eA
    refine ⟨fun w => A w + G.multiplier * L w,
      ⟨hA.1.add (analyticAt_const.mul hL.1),?_⟩,?_⟩
    · filter_upwards [hA.2,hL.2] with w hw hy
      simp only [comp_apply] at hw
      rw [iterate_succ',comp_apply,pow_succ']
      linear_combination hw + G.multiplier * hy
    · simp only [eA,eL,pow_succ,Nat.cast_add,Nat.cast_one]
      ring

end Germ

namespace Data
variable (S : Data) {n q : ℕ} {H : ℂ → ℂ}

theorem exact_resonance (hq : 0 < q) (hm : S.μ^q = 1) (hr : S.μ^n = 1)
    (hH : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0)
    (h : ∀ᶠ w in 𝓝 (0:ℂ),S.f w = S.μ*w + w^(n+1)*H w) :
    FiniteType S.center n := by
  have c : Jet.Contact S.f (fun w => S.μ*w) (n+1) H := by
    refine ⟨hH,?_⟩
    filter_upwards [h] with w hw
    rw [hw,add_sub_cancel_left]
  obtain ⟨L,hL,eL⟩ := S.germ.resonant_iterate hr c q
  have e : S.germ.multiplier^q = 1 := hm
  rw [e,mul_one] at eL
  have hl : L 0 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at eL
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') h0 eL.symm
  refine S.exact_of_return_expansion hq hm hL.1 hl ?_
  filter_upwards [hL.2] with w hw
  rw [e,one_mul] at hw
  exact (sub_eq_iff_eq_add.mp hw).trans (add_comm _ _)

end Data

end
end ANNS.ChapterIV.Suspension
