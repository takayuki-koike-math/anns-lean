module

public import Oka.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Division without denominators in families of polynomials. On a stratum of constant
degree it tests divisibility, and on each root it tests vanishing. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


theorem analytic_sum {α : Type} (s : Finset α) (f : α → V → ℂ) {p : V}
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) p) : AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) p := by
  simpa only [← Finset.sum_apply] using s.analyticAt_sum h

/-- A polynomial with analytic coefficient functions and a common degree bound. -/
structure AP (P : V → ℂ[X]) : Prop where
  analytic : ∀ i, AnalyticAt ℂ (fun x => (P x).coeff i) 0
  bound : ∃ N : ℕ, ∀ x, (P x).natDegree ≤ N

variable {P Q : V → ℂ[X]}

theorem AP.const (p : ℂ[X]) : AP (fun _ : V => p) :=
  ⟨fun _ => analyticAt_const, p.natDegree, fun _ => le_rfl⟩

theorem AP.c {a : V → ℂ} (ha : AnalyticAt ℂ a 0) : AP (fun x => C (a x)) := by
  refine ⟨fun i => ?_, 0, fun x => by simp⟩
  by_cases h : i = 0
  · simpa [h] using ha
  · simp only [coeff_C, h, ite_false]
    exact analyticAt_const

theorem AP.sub (hP : AP P) (hQ : AP Q) : AP (fun x => P x - Q x) := by
  obtain ⟨m, hm⟩ := hP.bound
  obtain ⟨n, hn⟩ := hQ.bound
  exact ⟨fun i => by simp only [coeff_sub]; exact (hP.analytic i).sub (hQ.analytic i),
    max m n, fun x => (natDegree_sub_le ..).trans (max_le_max (hm x) (hn x))⟩

theorem AP.mul (hP : AP P) (hQ : AP Q) : AP (fun x => P x * Q x) := by
  obtain ⟨m, hm⟩ := hP.bound
  obtain ⟨n, hn⟩ := hQ.bound
  refine ⟨fun i => ?_, m+n, fun x => natDegree_mul_le.trans (Nat.add_le_add (hm x) (hn x))⟩
  simp only [coeff_mul]
  exact analytic_sum (Finset.antidiagonal i) (fun a x => (P x).coeff a.1 * (Q x).coeff a.2)
    (fun a _ => (hP.analytic a.1).mul (hQ.analytic a.2))

theorem AP.deriv (hP : AP P) : AP (fun x => derivative (P x)) := by
  obtain ⟨m, hm⟩ := hP.bound
  refine ⟨fun i => ?_, m, fun x => (natDegree_derivative_le _).trans
    ((Nat.sub_le ..).trans (hm x))⟩
  simp only [coeff_derivative]
  exact (hP.analytic _).mul analyticAt_const

theorem AP.ofFn {n : ℕ} (c : Fin n → V → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) 0) :
    AP (fun x => Polynomial.ofFn n (fun i => c i x)) := by
  refine ⟨fun i => ?_, n, fun x => ?_⟩
  · by_cases hi : i < n
    · simp only [ofFn_coeff_eq_val_of_lt _ hi]
      exact hc _
    · simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi)]
      exact analyticAt_const
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun _ h => ofFn_coeff_eq_zero_of_ge _ h.le)

def cancelTop (d k : ℕ) (p q : ℂ[X]) : ℂ[X] :=
  C (p.coeff (d+1)) * q - C (q.coeff (d+1+k)) * (X^k * p)

/-- Remove k coefficients, multiplying by the leading coefficient at each step. -/
def prem (d : ℕ) : ℕ → ℂ[X] → ℂ[X] → ℂ[X]
  | 0, _, q => q
  | k+1, p, q => prem d k p (cancelTop d k p q)

theorem AP.prem (hP : AP P) (hQ : AP Q) (d k : ℕ) :
    AP (fun x => Second.prem d k (P x) (Q x)) := by
  induction k generalizing Q with
  | zero => exact hQ
  | succ k ih =>
    exact ih (((AP.c (hP.analytic _)).mul hQ).sub
      ((AP.c (hQ.analytic _)).mul ((AP.const (X^k)).mul hP)))

variable {p q : ℂ[X]} {d k : ℕ}

theorem cancelTop_bound (hp : p.natDegree ≤ d+1) (hq : q.natDegree ≤ d+1+k) :
    (cancelTop d k p q).natDegree ≤ d+k := by
  have hu : (X^k * p).natDegree ≤ d+1+k := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp only [cancelTop, coeff_sub, coeff_C_mul]
  by_cases he : i = d+1+k
  · rw [he, coeff_X_pow_mul, mul_comm, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (p := X^k * p) (show (X^k * p).natDegree < i by omega)]
    ring

theorem prem_bound (hp : p.natDegree ≤ d+1) (hq : q.natDegree ≤ d+k) :
    (prem d k p q).natDegree ≤ d := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => exact ih (cancelTop_bound hp (by omega))

theorem prem_eval_zero_iff (hp : p.coeff (d+1) ≠ 0) {y : ℂ} (hy : p.eval y = 0)
    (k : ℕ) (q : ℂ[X]) : (prem d k p q).eval y = 0 ↔ q.eval y = 0 := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [prem, ih]
    simp [cancelTop, hy, hp]

theorem prem_eq_zero_iff_dvd (hp : p.natDegree = d+1) (hq : q.natDegree ≤ d+k) :
    prem d k p q = 0 ↔ p ∣ q := by
  have h : p.coeff (d+1) ≠ 0 := by
    rw [← hp]
    exact leadingCoeff_ne_zero.mpr (by intro e; simp [e] at hp)
  induction k generalizing q with
  | zero =>
    rw [prem]
    refine ⟨fun e => e.symm ▸ dvd_zero p, fun hd => ?_⟩
    by_contra he
    have := natDegree_le_of_dvd hd he
    omega
  | succ k ih =>
    have ht := cancelTop_bound (q := q) (k := k) hp.le (by omega)
    refine (ih ht).trans ?_
    rw [cancelTop,
      dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_left p _) _),
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h)).dvd_mul_left]

theorem prem_linear {ι : Type} [Fintype ι] (d k : ℕ) (p : ℂ[X])
    (c : ι → ℂ) (a : ι → ℂ[X]) :
    prem d k p (∑ i, C (c i) * a i) = ∑ i, C (c i) * prem d k p (a i) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have hs : cancelTop d k p (∑ i, C (c i) * a i) =
        ∑ i, C (c i) * cancelTop d k p (a i) := by
      simp only [cancelTop, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_C_mul, map_sum, map_mul,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [prem, hs, ih]

end Oka.Second
