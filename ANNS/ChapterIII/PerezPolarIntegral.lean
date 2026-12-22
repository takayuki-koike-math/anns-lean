module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # ANNS III.3.22. Integrating a finite radial Laurent energy -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Real

namespace ANNS.ChapterIII.Dynamics.Perez.Polar

def bound (a : ℕ → ℝ) (N : ℕ) (r : ℝ) :=
  (2 * π) * (1 + ∑ n ∈ Finset.range N, a n / r ^ (2 * n + 4))

theorem bound_continuous (a : ℕ → ℝ) (N : ℕ) {ρ R : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (bound a N) (Icc ρ R) := by
  unfold bound
  refine continuousOn_const.mul (continuousOn_const.add ?_)
  refine continuousOn_finsetSum _ ?_
  intro n _
  exact continuousOn_const.div (continuousOn_id.pow _) fun r hr =>
    pow_ne_zero _ (hρ.trans_le hr.1).ne'

theorem term_derivative (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r : ℝ => a / (↑n + 1) * (1 / r ^ (2 * n + 2)))
      (-(2 * x) * (a / x ^ (2 * n + 4))) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).fun_div
    ((hasDerivAt_id' x).fun_pow (2 * n + 2)) (pow_ne_zero _ hx.ne')).const_mul
      (a / ((n : ℝ) + 1))
  convert h using 1
  rw [show 2 * n + 2 - 1 = 2 * n + 1 by rfl]
  push_cast
  field_simp
  ring

def primitive (a : ℕ → ℝ) (N : ℕ) (r : ℝ) :=
  π * (r ^ 2 - ∑ n ∈ Finset.range N, a n / (↑n + 1) * (1 / r ^ (2 * n + 2)))

theorem primitive_derivative (a : ℕ → ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive a N) (x * bound a N x) x := by
  have hs := HasDerivAt.fun_sum (u := Finset.range N)
    (A := fun n r => a n / (↑n + 1) * (1 / r ^ (2 * n + 2)))
    (A' := fun n => -(2 * x) * (a n / x ^ (2 * n + 4)))
    (fun n _ => term_derivative (a n) n hx)
  have h := (((hasDerivAt_id' x).fun_pow 2).sub hs).const_mul π
  have he : x * bound a N x = π * ((↑(2 : ℕ) : ℝ) * x ^ (2 - 1 : ℕ) * 1 -
      ∑ n ∈ Finset.range N, -(2 * x) * (a n / x ^ (2 * n + 4))) := by
    rw [bound, ← Finset.mul_sum]
    ring
  rw [he]
  exact h

theorem integrate_bound (a : ℕ → ℝ) (N : ℕ) {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) :
    (∫ r in ρ..R, r * bound a N r) =
      π * (R^2 - ρ^2 + ∑ n ∈ Finset.range N, a n / (↑n + 1) *
        (1 / ρ ^ (2 * n + 2) - 1 / R ^ (2 * n + 2))) := by
  have hc : ContinuousOn (fun r => r * bound a N r) (Icc ρ R) :=
    continuousOn_id.mul (bound_continuous a N hρ)
  have hd : ∀ x ∈ uIcc ρ R, HasDerivAt (primitive a N) (x * bound a N x) x := by
    rw [uIcc_of_le hR]
    exact fun x hx => primitive_derivative a N (hρ.trans_le hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hR)]
  simp only [primitive,mul_sub,Finset.sum_sub_distrib]
  ring

end ANNS.ChapterIII.Dynamics.Perez.Polar
