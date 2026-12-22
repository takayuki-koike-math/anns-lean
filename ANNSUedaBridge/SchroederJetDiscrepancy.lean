module

public import ANNSUedaBridge.SchroederJetPost
public import ANNSUedaBridge.SchroederProposition

/-! # ANNS IV.8.11. The inverse comparison and the source frame of (294) -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {f g h F G : ℂ → ℂ} {l a b : ℂ} {u : Jet n}

/-- The discrepancy (294) on the generator, with g = h⁻¹. -/
def discrepancy (f : ℂ → ℂ) (l : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  l⁻¹ * g (f z) - g z

/-- Pull back a correction by the original germ, then return to the source
frame. Only the linear term of f contributes in degree n. -/
theorem transport_jet (hn : 2 ≤ n) (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0)
    (h₀ : f 0 = 0) (hd : deriv f 0 = l) (b : ℂ) :
    Order (n+1) (fun z => l⁻¹ * (b * (f z)^n) - transport l n b * z^n) := by
  have e := power_linear_part hf h₀ n
  rw [hd] at e
  apply (e.scale (l⁻¹ * b)).same
  filter_upwards with z
  rw [transport_apply, mul_pow]
  have h : l^n = l^(n-1)*l := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [h]
  field_simp

/-- For the natural comparison h⁻¹ the coefficient in (294) is r/l. -/
theorem discrepancy_294 (hn : 2 ≤ n) (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0)
    (h₀ : f 0 = 0) (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) (w : InverseAt h g)
    (v : Leading (f ∘ h) (fun z => h (l*z)) n a) :
    Order (n+1) (fun z => discrepancy f l g z - a/l*z^n) := by
  have hc : AnalyticAt ℂ (f ∘ h) 0 :=
    (show AnalyticAt ℂ f (h 0) by rwa [hz]).comp hh
  have hm : AnalyticAt ℂ (fun z => h (l*z)) 0 :=
    (scaled (has_series hh) l).analyticAt
  have t := (v.post_one (by omega) hc hm (by rw [comp_apply,hz,h₀])
    (by rw [mul_zero,hz]) w.regular w.tangent).pre_one w.regular w.zero w.tangent
  have e : Leading (g ∘ f) (fun z => l * g z) n a := by
    apply t.congr
    · filter_upwards [w.right] with z e
      simp only [comp_apply,e]
    · have tc : ContinuousAt (fun z => l*g z) 0 :=
        continuousAt_const.mul w.regular.continuousAt
      have tg : Tendsto (fun z => l*g z) (𝓝 0) (𝓝 0) := by
        simpa only [w.zero,mul_zero] using tc.tendsto
      exact tg.eventually w.left
  apply (Order.scale e l⁻¹).same
  filter_upwards with z
  simp only [discrepancy,comp_apply]
  field_simp

namespace Fixed
variable (v : Fixed (series f) l u)
include v

/-- Every lift is invertible as a germ and realizes the specified
normalized discrepancy for its inverse. -/
theorem comparison (hf : AnalyticAt ℂ f 0) (w : Represents u h) :
    ∃ g, InverseAt h g ∧ Order (n+1) (fun z => discrepancy f l g z -
      (remainder (series f) u / l - delta l n ((series h).coeff n)) * z^n) := by
  have ht := v.tangent w
  obtain ⟨g,hg⟩ := inverse_at w.1 ht.1 ht.2
  have h₀ := (exponent (has_series hf)).1.symm.trans v.origin
  have e := equation_318 (has_series hf) (has_series w.1) ht.1 (v.lower w.jet_eq)
  have ans := discrepancy_294 v.degree v.nonzero hf h₀ w.1 ht.1 hg
    (a := defect (series f) l (series h) n) e
  rw [v.normalized_change_of_lift w.jet_eq] at ans
  exact ⟨g,hg,ans⟩

/-- Any inverse representative in (294) defines the same quotient class. -/
theorem comparison_class (hf : AnalyticAt ℂ f 0) (w : Represents u h)
    (i : InverseAt h g)
    (e : Order (n+1) (fun z => discrepancy f l g z - a*z^n)) :
    (LinearMap.range (delta l n)).mkQ a = obs (series f) l u := by
  have ht := v.tangent w
  have h₀ := (exponent (has_series hf)).1.symm.trans v.origin
  have t := equation_318 (has_series hf) (has_series w.1) ht.1 (v.lower w.jet_eq)
  have ans := discrepancy_294 v.degree v.nonzero hf h₀ w.1 ht.1 i
    (a := defect (series f) l (series h) n) t
  rw [leading_unique (f := discrepancy f l g) e ans]
  exact v.class_of_lift w.jet_eq

/-- The component Φ = h⁻¹ changes by minus the change of h. -/
theorem inverse_sign (w : InverseAt (corrected u b) G)
    (i : InverseAt (corrected u a) F) : Leading G F n (a-b) := by
  have e : Leading (corrected u b) (corrected u a) n (b-a) := by
    unfold Leading
    simp only [corrected_diff, sub_self]
    exact isBigO_zero _ _
  have t := e.inverse (by have := v.degree; omega)
    (corrected_expansion u b).analyticAt (corrected_expansion u a).analyticAt
    (v.tangent (represents_corrected u b)).1 (v.tangent (represents_corrected u a)).1 w i
  rwa [neg_sub] at t

end Fixed

end ANNS.ChapterIV.Conjugacy
