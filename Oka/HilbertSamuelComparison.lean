module

public import Oka.HilbertSamuelLeading

/-! Eventual inequalities compare polynomial degrees and the leading coefficients in equal degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {b c : ℕ → ℕ} {P Q : Polynomial ℚ} {f : ℚ → ℚ} {t : ℚ}

theorem top_nonneg (v : P.natDegree ≤ d)
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ P.eval (n : ℚ)) : 0 ≤ P.coeff d := by
  rcases v.eq_or_lt with rfl|l
  · rw [Polynomial.coeff_natDegree]
    exact leading_nonneg h
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt l]

theorem compare_coeff (v : P.natDegree ≤ d) (t : Q.natDegree ≤ d)
    (h : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) ≤ Q.eval (n : ℚ)) :
    P.coeff d ≤ Q.coeff d := by
  rw [← sub_nonneg,← Polynomial.coeff_sub]
  apply top_nonneg ((Polynomial.natDegree_sub_le _ _).trans (max_le t v))
  filter_upwards [h] with _ l
  rw [Polynomial.eval_sub]
  exact sub_nonneg.mpr l

theorem compare_degree (u : 0 ≤ P.leadingCoeff)
    (h : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) ≤ Q.eval (n : ℚ)) :
    P.natDegree ≤ Q.natDegree := by
  by_contra! a
  have t := compare_coeff le_rfl a.le h
  rw [Polynomial.coeff_natDegree,Polynomial.coeff_eq_zero_of_natDegree_lt a] at t
  have l : P ≠ 0 := fun e => by rw [e,Polynomial.natDegree_zero] at a; omega
  exact Polynomial.leadingCoeff_ne_zero.mpr l (le_antisymm t u)

theorem Law.compare (u : Law b P) (v : Law c Q)
    (h : ∀ᶠ n : ℕ in atTop, b n ≤ c n) :
    ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) ≤ Q.eval (n : ℚ) := by
  filter_upwards [u,v,h] with _ t k l
  rw [t,k]
  exact Nat.cast_le.mpr l

theorem Law.degree_le (u : Law b P) (v : Law c Q)
    (h : ∀ᶠ n : ℕ in atTop, b n ≤ c n) : P.natDegree ≤ Q.natDegree :=
  compare_degree u.nonneg (u.compare v h)

theorem Law.multiplicity_le (u : Law b P) (v : Law c Q)
    (h : ∀ᶠ n : ℕ in atTop, b n ≤ c n) (e : P.natDegree = Q.natDegree) :
    multiplicity b ≤ multiplicity c := by
  have k := compare_coeff le_rfl e.ge (u.compare v h)
  rw [Polynomial.coeff_natDegree,e,Polynomial.coeff_natDegree] at k
  rw [← Nat.cast_le (α := ℚ),u.formula,v.formula,e]
  exact mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)
end Oka.Grauert.HilbertSamuel
