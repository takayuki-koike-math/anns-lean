module

public import Oka.LinearTests

/-! At fixed positive degree, vanishing on a whole fibre is a finite system
of linear equations in the coefficients. The derivative criterion includes multiple roots. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def word (n : ℕ) (v : Fin (n+1) → ℂ) := ofFn (n+1) v

theorem word_eq (n : ℕ) (v : Fin (n+1) → ℂ) :
    word n v = ∑ i, C (v i) * X ^ i.val := by
  simp only [word, ofFn_eq_sum_monomial, C_mul_X_pow_eq_monomial]

theorem word_eval (n : ℕ) (v : Fin (n+1) → ℂ) (y : ℂ) :
    (word n v).eval y = ∑ i, v i * y ^ i.val := by
  simp only [word_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem poly_zero {p : ℂ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    p = 0 ↔ ∀ i : Fin (n+1), p.coeff i.val = 0 := by
  refine ⟨fun he i => by simp [he], fun he => ?_⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < n+1
  · exact he ⟨i, hi⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

def testCoeff (d n : ℕ) (p : ℂ[X]) (j : Fin (d+1)) (i : Fin (n+1)) : ℂ :=
  (prem d n p (derivative p * X ^ i.val)).coeff j.val

theorem word_test {p : ℂ[X]} {d : ℕ} (hp : p.natDegree = d+1)
    (n : ℕ) (v : Fin (n+1) → ℂ) :
    (∀ y : ℂ, p.eval y = 0 → (word n v).eval y = 0) ↔
      ∀ j, ∑ i, testCoeff d n p j i * v i = 0 := by
  have hn : p ≠ 0 := by intro he; simp [he] at hp
  have hb : (derivative p * word n v).natDegree ≤ d+n := by
    refine natDegree_mul_le.trans (Nat.add_le_add ((natDegree_derivative_le _).trans ?_) ?_)
    · omega
    · exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) v)
  have he : derivative p * word n v = ∑ i, C (v i) * (derivative p * X^i.val) := by
    rw [word_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine (isRoot_of_isRoot_iff_dvd_derivative_mul (g := word n v) hn).trans ?_
  rw [← prem_eq_zero_iff_dvd hp hb, poly_zero (prem_bound hp.le hb),
    he, prem_linear]
  simp only [testCoeff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    coeff_C_mul, mul_comm]

/-- A finite conjunction of linear tests on analytic subsets. Keeping this stronger
result allows elimination to be iterated along projections of higher relative dimension. -/
inductive Tests {I : Type} [Fintype I] (p : V) : (V → (I → ℂ) → Prop) → Prop where
  | equation {S : Set V} (h : AnalyticSetAt S p) (a : I → V → ℂ)
      (ha : ∀ i, AnalyticAt ℂ (a i) p) :
      Tests p (fun x v => x ∈ S → (∑ i, a i x * v i) = 0)
  | trivial : Tests p (fun _ _ => True)
  | and {A B} (h : Tests p A) (k : Tests p B) : Tests p (fun x v => A x v ∧ B x v)
  | all {J : Type} [Fintype J] (F : J → V → (I → ℂ) → Prop)
      (h : ∀ j, Tests p (F j)) : Tests p (fun x v => ∀ j, F j x v)

variable {I : Type} [Fintype I] {p : V} {A B : V → (I → ℂ) → Prop}

theorem Tests.congr (h : Tests p A) (e : ∀ x v, A x v ↔ B x v) : Tests p B := by
  rwa [show B = A by funext x v; exact propext (e x v).symm]

theorem Tests.restricts [FiniteDimensional ℂ V] (h : Tests p A) (ind : OkaII V) :
    Restricts p A := by
  induction h with
  | equation h a ha => exact Restricts.equation (ind _ _ h) a ha
  | trivial => exact Restricts.trivial _
  | and _ _ i j => exact i.and j
  | all F _ ih => exact Restricts.all F ih

theorem fixed_tests {Z : Set V} (hZ : AnalyticSetAt Z 0)
    {a : V → ℂ} (ha : AnalyticAt ℂ a 0) {P : V → ℂ[X]} (hP : AP P)
    {d : ℕ} (hd : ∀ x ∈ Z, a x ≠ 0 → (P x).natDegree = d+1) (n : ℕ) :
    Tests (0 : V) (fun x v => x ∈ Z → a x ≠ 0 →
      ∀ y : ℂ, (P x).eval y = 0 → (word n v).eval y = 0) := by
  let t (j : Fin (d+1)) (i : Fin (n+1)) (x : V) := a x * testCoeff d n (P x) j i
  have ht (j i) : AnalyticAt ℂ (t j i) 0 :=
    ha.mul ((hP.prem (hP.deriv.mul (AP.const (X^i.val))) d n).analytic j.val)
  have h := Tests.all _ (fun j => Tests.equation hZ (t j) (ht j))
  apply h.congr
  intro x v
  simp only [t, mul_assoc, ← Finset.mul_sum]
  by_cases hx : x ∈ Z
  · by_cases hax : a x = 0
    · simp [hax]
    · simp [hx, hax, word_test (hd x hx hax)]
  · simp [hx]

variable [FiniteDimensional ℂ V]

theorem roots_fixed (ind : OkaII V) {Z : Set V} (hZ : AnalyticSetAt Z 0)
    {a : V → ℂ} (ha : AnalyticAt ℂ a 0) {P : V → ℂ[X]} (hP : AP P)
    {d : ℕ} (hd : ∀ x ∈ Z, a x ≠ 0 → (P x).natDegree = d+1) (n : ℕ) :
    Restricts (0 : V) (fun x v => x ∈ Z → a x ≠ 0 →
      ∀ y : ℂ, (P x).eval y = 0 → (word n v).eval y = 0) :=
  (fixed_tests hZ ha hP hd n).restricts ind

end Oka.Second
