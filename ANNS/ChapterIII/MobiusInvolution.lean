module

public import ANNSUeda.Suspension.Koenigs

/-!
# ANNS III.3.16. A linearizing coordinate for a Möbius involution

The family −w/(1+a w) fixes 0 and has multiplier −1. Its normalized
coordinate w/(1−a w/2) goes from the linear model to the given germ.
All identities involving division are local at 0.
-/

@[expose] public section
open Filter
open scoped Topology
open ANNS.ChapterIV.Suspension.Koenigs

namespace ANNS.ChapterIII.Dynamics
noncomputable section

namespace MobiusInvolution

def map (a w : ℂ) : ℂ := -w / (1 + a * w)
def coord (a w : ℂ) : ℂ := w / (1 - a * w / 2)

private theorem denom (a : ℂ) : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + a * w ≠ 0 := by
  have h : ContinuousAt (fun z : ℂ => 1 + a * z) 0 := by fun_prop
  exact h.eventually_ne (by simp)

theorem analytic (a : ℂ) : AnalyticAt ℂ (map a) 0 :=
  (analyticAt_id.neg).div (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    (by simp)

theorem first (a : ℂ) : deriv (map a) 0 = -1 := by
  have h := hasDerivAt_id' (0 : ℂ)
  exact (h.neg.div ((h.const_mul a).const_add 1) (by simp)).deriv.trans (by simp)

theorem expansion (a : ℂ) : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), map a w = -w + a * w^2 + w^3 * u w := by
  refine ⟨fun w => -(a^2) / (1 + a * w), ?_, ?_⟩
  · exact analyticAt_const.div (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
      (by simp)
  · filter_upwards [denom a] with w hw
    unfold map
    rw [div_eq_iff hw, add_mul, mul_assoc (w^3), div_mul_cancel₀ _ hw]
    ring

theorem order_two (a : ℂ) :
    (∀ᶠ w in 𝓝 (0 : ℂ), map a (map a w) = w) ∧
      ¬ (map a =ᶠ[𝓝 (0 : ℂ)] id) := by
  constructor
  · filter_upwards [denom a] with w hw
    have e : 1 + a * map a w = 1 / (1 + a * w) := by
      unfold map
      field_simp
      ring
    change -map a w / (1 + a * map a w) = w
    rw [e]
    unfold map
    rw [← neg_div, div_div_div_cancel_right₀ hw, neg_neg, div_one]
  · intro h
    have hh := h.deriv_eq
    rw [first, deriv_id] at hh
    norm_num at hh

theorem coordinate (a : ℂ) : Linearizing (map a) (-1) (coord a) := by
  refine ⟨?_, by simp [coord], ?_, ?_⟩
  · exact analyticAt_id.div (analyticAt_const.sub
      ((analyticAt_const.mul analyticAt_id).div analyticAt_const (by norm_num)))
      (by simp)
  · have h := hasDerivAt_id' (0 : ℂ)
    exact (h.div (((h.const_mul a).div_const 2).const_sub 1) (by simp)).deriv.trans (by simp)
  · have small : ∀ᶠ w in 𝓝 (0 : ℂ), 1 - a * w / 2 ≠ 0 := by
      have h : ContinuousAt (fun z : ℂ => 1 - a * z / 2) 0 := by fun_prop
      exact h.eventually_ne (by simp)
    filter_upwards [small] with w hw
    have e : 1 + a * coord a w = (1 - a * (-1*w) / 2) / (1 - a * w / 2) := by
      unfold coord
      rw [eq_div_iff hw, add_mul, mul_assoc a, div_mul_cancel₀ _ hw]
      ring
    change -coord a w / (1 + a * coord a w) = coord a (-1*w)
    rw [e]
    unfold coord
    rw [← neg_div, div_div_div_cancel_right₀ hw, neg_one_mul]

end MobiusInvolution

/-- Example III.3.16, including the analytic remainder of the Taylor expansion. -/
theorem example_3_16 :
    let f := fun w : ℂ => -w / (1 + w)
    let h := fun w : ℂ => w / (1 - w / 2)
    AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ deriv f 0 = -1 ∧
    (∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ), f w = -w + w^2 + w^3 * u w) ∧
    (∀ᶠ w in 𝓝 (0 : ℂ), f (f w) = w) ∧ ¬ (f =ᶠ[𝓝 (0 : ℂ)] id) ∧
    Linearizing f (-1) h := by
  have e : MobiusInvolution.map 1 = fun w : ℂ => -w/(1+w) := by
    funext w
    simp [MobiusInvolution.map]
  have u : MobiusInvolution.coord 1 = fun w : ℂ => w/(1-w/2) := by
    funext w
    simp [MobiusInvolution.coord]
  have facts :=
    And.intro (MobiusInvolution.analytic 1)
      (And.intro (show MobiusInvolution.map 1 0 = 0 by simp [MobiusInvolution.map])
      (And.intro (MobiusInvolution.first 1) (And.intro (MobiusInvolution.expansion 1)
      (And.intro (MobiusInvolution.order_two 1).1 (And.intro (MobiusInvolution.order_two 1).2
        (MobiusInvolution.coordinate 1))))))
  simpa only [e, u, one_mul] using facts

end
end ANNS.ChapterIII.Dynamics
