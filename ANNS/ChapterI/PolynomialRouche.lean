module

public import ANNS.ChapterI.RoucheFactors

/-! # Exercise I.1(ii). Rouché's theorem for monic polynomials with multiplicities. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RootContinuity.Rouche

open Filter Topology Complex Metric Polynomial
open scoped BigOperators
variable {n : ℕ}

def diskCount (z : Fin n → ℂ) (a : ℂ) (r : ℝ) :=
  ∑ i,if dist (z i) a < r then 1 else (0 : ℕ)

theorem product_eq (z : Fin n → ℂ) (x : ℂ) :
    (rootPolynomial z).eval x=∏ i,(x-z i) := by
  simp [rootPolynomial,Polynomial.eval_prod]

theorem no_factor_on_sphere (z : Fin n → ℂ) {a : ℂ} {r : ℝ}
    (h : ∀ x ∈ sphere a r,(rootPolynomial z).eval x ≠ 0) :
    ∀ i,z i ∉ sphere a r := by
  intro i hi
  apply h _ hi
  rw [product_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem polynomial_turns (z : Fin n → ℂ) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ sphere a r,(rootPolynomial z).eval x ≠ 0) :
    HasTurns (fun t ↦ (rootPolynomial z).eval (point a r t)) (diskCount z a r) := by
  simp_rw [product_eq]
  exact prod_turns Finset.univ (fun i t ↦ point a r t-z i) _
    (fun i ↦ factor a (z i) hr (no_factor_on_sphere z h i))

/-- Each index is counted, including repetitions of the same root. -/
theorem rouche (z w : Fin n → ℂ) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ sphere a r,‖(rootPolynomial w).eval x-(rootPolynomial z).eval x‖ <
      ‖(rootPolynomial z).eval x‖) :
    diskCount z a r=diskCount w a r := by
  have hz (x) (hx : x ∈ sphere a r) : (rootPolynomial z).eval x ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (h x hx))
  have hw (x) (hx : x ∈ sphere a r) : (rootPolynomial w).eval x ≠ 0 := by
    intro he
    have hh := h x hx
    rw [he,zero_sub,norm_neg] at hh
    exact lt_irrefl _ hh
  have hc (u : Fin n → ℂ) := (rootPolynomial u).continuous.comp (point_cont a r)
  have he (u : Fin n → ℂ) :
      (rootPolynomial u).eval (point a r 1)=(rootPolynomial u).eval (point a r 0) := by
    rw [point,point,phase_period]
  exact ((polynomial_turns z hr hz).perturb (hc z) (hc w) (he z) (he w)
    (fun t ↦ h _ (point_mem a hr t))).unique (polynomial_turns w hr hw)

end ANNS.RootContinuity.Rouche
