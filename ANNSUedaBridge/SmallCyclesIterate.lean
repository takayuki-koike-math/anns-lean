module

public import ANNSUedaBridge.FlowCorollary

/-! # ANNS III.3.14–15, IV.7.4. The degree, leading term and tangent of an iterate. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


/-- A normalized polynomial, with the intermediate coefficients unrestricted. -/
structure Normalized (P : ℂ[X]) (d : ℕ) (μ : ℂ) : Prop where
  two : 2 ≤ d
  monic : P.Monic
  degree : P.natDegree = d
  fixed : P.eval 0 = 0
  tangent : (derivative P).eval 0 = μ

def value (P : ℂ[X]) (w : ℂ) : ℂ := P.eval w

def it (P : ℂ[X]) : ℕ → ℂ[X]
  | 0 => X
  | n+1 => P.comp (it P n)

theorem it_eval (P : ℂ[X]) (n : ℕ) (w : ℂ) :
    (it P n).eval w = (value P)^[n] w := by
  induction n with
  | zero => exact eval_X
  | succ n ih => rw [it,eval_comp,ih,iterate_succ_apply']; rfl

namespace Normalized
variable (h : Normalized P d μ)
include h

theorem it_degree (n : ℕ) : (it P n).natDegree = d^n := by
  induction n with
  | zero => simp [it]
  | succ n ih => rw [it,natDegree_comp,h.degree,ih,pow_succ']

theorem it_monic (n : ℕ) : (it P n).Monic := by
  induction n with
  | zero => exact monic_X
  | succ n ih =>
    exact h.monic.comp ih (by rw [h.it_degree]; exact pow_ne_zero _ (by have := h.two; omega))

theorem it_zero (n : ℕ) : (it P n).eval 0 = 0 := by
  induction n with
  | zero => exact eval_X
  | succ n ih => rw [it,eval_comp,ih,h.fixed]

theorem it_deriv (n : ℕ) : (derivative (it P n)).eval 0 = μ^n := by
  induction n with
  | zero => simp [it]
  | succ n ih => rw [it,derivative_comp,eval_mul,eval_comp,h.it_zero,h.tangent,ih,pow_succ]

theorem it_gt (hn : 0 < n) : (X : ℂ[X]).natDegree < (it P n).natDegree := by
  rw [natDegree_X,h.it_degree]
  exact one_lt_pow₀ (by have := h.two; omega) hn.ne'

end Normalized

end
end ANNS.ChapterIII.SmallCycles
