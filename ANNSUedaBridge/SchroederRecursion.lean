module

public import ANNSUedaBridge.SchroederRotation

/-! # ANNS III.3.10. The normalized coefficient recursion (252) is equivalent to the formal functional equation -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


/-- The multiplier is explicit, to keep the nonresonance condition separate. -/
structure Recursion (a : ℕ → ℂ) (μ : ℂ) (b : ℕ → ℂ) : Prop where
  zero : b 0 = 0
  one : b 1 = 1
  step : ∀ n : ℕ, 2 ≤ n → (μ^n - μ) * b n = nonlinear a b n

theorem equation_iff (hp : p.coeff 0 = 0) (hμ : p.coeff 1 = μ)
    (q0 : q.coeff 0 = 0) (q1 : q.coeff 1 = 1) :
    p.comp q = q.compContinuousLinearMap (dilation μ) ↔
      Recursion p.coeff μ q.coeff := by
  constructor
  · intro e
    refine ⟨q0,q1,fun n hn => ?_⟩
    have eqn := congrArg (fun r : Series => r.coeff n) e
    change (p.comp q).coeff n = _ at eqn
    rw [composition _ _ (by omega : 0 < n),hμ,dilation_coeff] at eqn
    linear_combination -eqn
  intro v
  apply coefficient_ext
  intro n
  rw [dilation_coeff]
  by_cases h : 2 ≤ n
  · rw [composition _ _ (by omega : 0 < n),hμ,← v.step n h]
    ring
  interval_cases n
  · rw [comp_zero,hp,q0,mul_zero]
  · rw [comp_one,hμ,pow_one]

theorem exponent (hh : HasFPowerSeriesAt h q 0) :
    q.coeff 0 = h 0 ∧ q.coeff 1 = deriv h 0 :=
  ⟨hh.coeff_zero _,hh.hasDerivAt.deriv.symm⟩

theorem analytic_iff (hf : HasFPowerSeriesAt f p 0) (h0 : f 0 = 0) (hμ : deriv f 0 = μ)
    (hh : HasFPowerSeriesAt h q 0) :
    Linearizing f μ h ↔ Recursion p.coeff μ q.coeff := by
  have e : h 0 = 0 → HasFPowerSeriesAt (f ∘ h) (p.comp q) 0 := by
    intro t
    exact (show HasFPowerSeriesAt f p (h 0) by rwa [t]).comp hh
  have hp := (exponent hf).1.trans h0
  have hm := (exponent hf).2.trans hμ
  constructor
  · intro v
    exact (equation_iff hp hm ((exponent hh).1.trans v.zero) ((exponent hh).2.trans v.first)).mp
      ((same_germ (e v.zero) (scaled hh μ)).mp v.equation)
  intro v
  have hz := (exponent hh).1.symm.trans v.zero
  exact ⟨hh.analyticAt,hz,(exponent hh).2.symm.trans v.one,
    (same_germ (e hz) (scaled hh μ)).mpr ((equation_iff hp hm v.zero v.one).mpr v)⟩

end Schroeder

end
end ANNS.ChapterIII.Dynamics
