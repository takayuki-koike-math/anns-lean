module

public import Oka.Germ

@[expose] public section
/-! Polynomials in one variable over the ring of holomorphic germs on the base.
Evaluation in the last coordinate produces a holomorphic germ on the product. -/

noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def coefficientPolynomial {B : Type*} (c : B → ℕ → ℂ) : ℕ → B → ℂ[X]
  | 0, _ => 0
  | n + 1, x => coefficientPolynomial c n x + C (c x n) * X ^ n

theorem coefficientPolynomial_eval_sum {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (y : ℂ) :
    (coefficientPolynomial c n x).eval y =
      ∑ i ∈ Finset.range n, c x i * y ^ i := by
  induction n with
  | zero => simp [coefficientPolynomial]
  | succ n ih =>
    simp only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Finset.sum_range_succ, ih]

def finiteCoefficientPolynomial {R : Type*} [Semiring R] (a : ℕ → R) : ℕ → R[X]
  | 0 => 0
  | n + 1 => finiteCoefficientPolynomial a n + C (a n) * X ^ n

theorem finiteCoefficientPolynomial_map {R S : Type*} [Semiring R] [Semiring S]
    (a : ℕ → R) (n : ℕ) (φ : R →+* S) :
    (finiteCoefficientPolynomial a n).map φ = finiteCoefficientPolynomial (fun i => φ (a i)) n := by
  induction n with
  | zero => simp [finiteCoefficientPolynomial]
  | succ n ih => simp only [finiteCoefficientPolynomial, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ih]

theorem finiteCoefficientPolynomial_congr {R : Type*} [Semiring R]
    (a b : ℕ → R) (n : ℕ) (h : ∀ i < n, a i = b i) :
    finiteCoefficientPolynomial a n = finiteCoefficientPolynomial b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finiteCoefficientPolynomial, finiteCoefficientPolynomial, h n (by omega),
      ih (fun i hi => h i (by omega))]

theorem finiteCoefficientPolynomial_degree_lt {R : Type*} [Semiring R]
    (a : ℕ → R) (n : ℕ) : (finiteCoefficientPolynomial a n).degree < (n : WithBot ℕ) := by
  induction n with
  | zero => simp [finiteCoefficientPolynomial]
  | succ n ih =>
    have hn : (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (ih.trans hn) ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt hn))

theorem finiteCoefficientPolynomial_monic_degree {R : Type*} [Semiring R] [Nontrivial R]
    (a : ℕ → R) (k : ℕ) (h : a k = 1) :
    (finiteCoefficientPolynomial a (k + 1)).Monic ∧
      (finiteCoefficientPolynomial a (k + 1)).natDegree = k := by
  have he : finiteCoefficientPolynomial a (k + 1) = finiteCoefficientPolynomial a k + X ^ k := by
    simp only [finiteCoefficientPolynomial, h, map_one, one_mul]
  have hd : (finiteCoefficientPolynomial a k).degree < (X ^ k : R[X]).degree := by
    simpa only [Polynomial.degree_X_pow] using finiteCoefficientPolynomial_degree_lt a k
  rw [he]
  exact ⟨(monic_X_pow k).add_of_right hd,
    (Polynomial.natDegree_add_eq_right_of_degree_lt hd).trans (natDegree_X_pow k)⟩

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem finiteCoefficientPolynomial_complex (c : V → ℕ → ℂ) (n : ℕ) (x : V) :
    finiteCoefficientPolynomial (c x) n = coefficientPolynomial c n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finiteCoefficientPolynomial, coefficientPolynomial, ih]

theorem finiteCoefficientPolynomial_coeff {R : Type*} [Semiring R]
    (a : ℕ → R) (n j : ℕ) :
    (finiteCoefficientPolynomial a n).coeff j = if j < n then a j else 0 := by
  classical
  induction n with
  | zero => simp [finiteCoefficientPolynomial]
  | succ n ih =>
    rw [finiteCoefficientPolynomial, coeff_add, ih, coeff_C_mul_X_pow]
    by_cases hj : j = n
    · subst j; simp
    · by_cases hlt : j < n <;> simp [hj, hlt, show (j < n + 1) ↔ j < n by omega]

theorem finiteCoefficientPolynomial_coeff_eq {R : Type*} [Semiring R]
    (p : R[X]) (N : ℕ) (hN : p.degree < (N : WithBot ℕ)) :
    finiteCoefficientPolynomial p.coeff N = p := by
  ext j
  rw [finiteCoefficientPolynomial_coeff]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hN.trans_le (by exact_mod_cast Nat.le_of_not_gt hj))).symm

namespace HolGerm
def basePullback : (HolGerm V) →+* Germ (𝓝 (0 : V × ℂ)) ℂ where
  toFun a := a.val.compTendsto Prod.fst continuous_fst.continuousAt
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩
    rfl
  map_mul' := by
    rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩
    rfl

def evalLast : (HolGerm V)[X] →+* Germ (𝓝 (0 : V × ℂ)) ℂ :=
  Polynomial.eval₂RingHom basePullback ((fun z : V × ℂ => z.2) : Germ (𝓝 (0 : V × ℂ)) ℂ)

theorem evalLast_representative (p : (HolGerm V)[X]) :
    ∃ f : V × ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      (f : Germ (𝓝 (0 : V × ℂ)) ℂ) = evalLast p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf, he⟩ := hp
    obtain ⟨g, hg, hge⟩ := hq
    refine ⟨f + g, hf.add hg, ?_⟩
    change (f : Germ (𝓝 (0 : V × ℂ)) ℂ) + (g : Germ (𝓝 (0 : V × ℂ)) ℂ) = _
    rw [he, hge, map_add]
  | monomial n a =>
    have hcomp : AnalyticAt ℂ (fun z : V × ℂ => a.representative z.1) 0 :=
      a.representative_analytic.comp_of_eq
        (show AnalyticAt ℂ Prod.fst (0 : V × ℂ) from analyticAt_fst) rfl
    refine ⟨fun z => a.representative z.1 * z.2 ^ n,
      hcomp.mul (analyticAt_snd.pow n), ?_⟩
    change _ = Polynomial.eval₂ basePullback _ (monomial n a)
    rw [Polynomial.eval₂_monomial]
    change ((fun z : V × ℂ => a.representative z.1) : Germ (𝓝 (0 : V × ℂ)) ℂ) *
      ((fun z : V × ℂ => z.2) : Germ (𝓝 (0 : V × ℂ)) ℂ) ^ n = _
    congr 1
    change _ = a.val.compTendsto (fun z : V × ℂ => z.1)
      (show Tendsto (fun z : V × ℂ => z.1) (𝓝 (0 : V × ℂ)) (𝓝 (0 : V)) from continuous_fst.continuousAt)
    rw [← a.representative_germ]
    rfl

theorem finite_polynomial_evalLast (a : ℕ → (HolGerm V))
    (c : V → ℕ → ℂ) (n : ℕ)
    (ha : ∀ i < n, (a i).val = ((fun x => c x i) : Germ (𝓝 (0 : V)) ℂ)) :
    evalLast (finiteCoefficientPolynomial a n) =
      ((fun z : V × ℂ => (coefficientPolynomial c n z.1).eval z.2) :
        Germ (𝓝 (0 : V × ℂ)) ℂ) := by
  induction n with
  | zero =>
    simp only [finiteCoefficientPolynomial, map_zero, coefficientPolynomial, Polynomial.eval_zero]
    rfl
  | succ n ih =>
    have hc : basePullback (a n) = ((fun z : V × ℂ => c z.1 n) : Germ (𝓝 (0 : V × ℂ)) ℂ) := by
      change (a n).val.compTendsto (fun z : V × ℂ => z.1)
        (show Tendsto (fun z : V × ℂ => z.1) (𝓝 (0 : V × ℂ)) (𝓝 (0 : V)) from continuous_fst.continuousAt) = _
      rw [ha n (by omega)]
      rfl
    rw [finiteCoefficientPolynomial, map_add, map_mul, map_pow,
      ih (fun i hi => ha i (by omega))]
    have hC : evalLast (C (a n)) = basePullback (a n) := by
      simp only [evalLast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have hX : evalLast X = ((fun z : V × ℂ => z.2) : Germ (𝓝 (0 : V × ℂ)) ℂ) := by
      simp only [evalLast, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hC, hX, hc]
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun z => by
      simp only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; rfl)

def polynomial : (HolGerm V)[X] →+* (HolGerm (V × ℂ)) where
  toFun p := ⟨HolGerm.evalLast p,
    HolGerm.evalLast_representative p⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' p q := Subtype.ext (map_add _ p q)
  map_mul' p q := Subtype.ext (map_mul _ p q)

def coefficientFunction (p : (HolGerm V)[X]) (x : V) (i : ℕ) : ℂ :=
  (p.coeff i).representative x

def polynomialFunction (p : (HolGerm V)[X]) (N : ℕ) (z : V × ℂ) : ℂ :=
  (coefficientPolynomial (coefficientFunction p) N z.1).eval z.2

theorem polynomialFunction_analytic (p : (HolGerm V)[X]) (N : ℕ) :
    AnalyticAt ℂ (polynomialFunction p N) 0 := by
  have hterm (i : ℕ) : AnalyticAt ℂ
      (fun z : V × ℂ => (p.coeff i).representative z.1 * z.2 ^ i) 0 :=
    ((p.coeff i).representative_analytic.comp_of_eq
      (show AnalyticAt ℂ Prod.fst (0 : V × ℂ) from analyticAt_fst) rfl).mul
      (analyticAt_snd.pow i)
  have hsum := Finset.analyticAt_sum (Finset.range N) (fun i _ => hterm i)
  convert hsum using 1
  funext z
  simpa only [Finset.sum_apply, polynomialFunction, coefficientFunction] using
    (coefficientPolynomial_eval_sum (coefficientFunction p) N z.1 z.2)

theorem polynomialFunction_germ (p : (HolGerm V)[X]) (N : ℕ)
    (hN : p.degree < (N : WithBot ℕ)) :
    ofFun (polynomialFunction p N) (polynomialFunction_analytic p N) = polynomial p := by
  apply Subtype.ext
  have he := HolGerm.finite_polynomial_evalLast p.coeff (coefficientFunction p) N
    (fun i _ => (p.coeff i).representative_germ.symm)
  rw [finiteCoefficientPolynomial_coeff_eq p N hN] at he
  exact he.symm

theorem polynomialFunction_center (p : (HolGerm V)[X]) (N : ℕ)
    (hN : p.degree < (N : WithBot ℕ)) (y : ℂ) :
    polynomialFunction p N (0, y) = (p.map HolGerm.value).eval y := by
  have hc (i : ℕ) : coefficientFunction p 0 i = HolGerm.value (p.coeff i) :=
    congrArg Germ.value (p.coeff i).representative_germ
  dsimp [polynomialFunction]
  rw [← finiteCoefficientPolynomial_complex, finiteCoefficientPolynomial_congr _ _ N (fun i _ => hc i),
    ← finiteCoefficientPolynomial_map, finiteCoefficientPolynomial_coeff_eq p N hN]

theorem polynomial_eq_zero_iff (p : (HolGerm V)[X]) :
    polynomial p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    let N := p.natDegree + 1
    have hN : p.degree < (N : WithBot ℕ) := degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p.natDegree))
    have he := congrArg Subtype.val ((polynomialFunction_germ p N hN).trans hp)
    have hev : ∀ᶠ z in 𝓝 (0 : V × ℂ), polynomialFunction p N z = 0 := Germ.coe_eq.mp he
    obtain ⟨δ, hδ, hv⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hf (x : V) (hx : x ∈ ball 0 δ) : coefficientPolynomial (coefficientFunction p) N x = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 hδ)).mono
      intro y hy
      apply hv (x, y)
      rw [mem_ball, dist_zero_right, Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy)
    ext i : 2
    by_cases hi : i < N
    · apply Subtype.ext
      rw [← (p.coeff i).representative_germ]
      apply Germ.coe_eq.mpr
      filter_upwards [ball_mem_nhds (0 : V) hδ] with x hx
      have hh := congrArg (fun q : ℂ[X] => q.coeff i) (hf x hx)
      rw [← finiteCoefficientPolynomial_complex, finiteCoefficientPolynomial_coeff] at hh
      simpa only [hi, ite_true, coeff_zero, coefficientFunction] using hh
    · exact coeff_eq_zero_of_natDegree_lt (by dsimp [N] at hi; omega)
  · rintro rfl; exact map_zero (polynomial (V := V))

theorem polynomial_injective : Function.Injective (polynomial (V := V)) := by
  intro p q hpq
  apply sub_eq_zero.mp
  apply (polynomial_eq_zero_iff _).mp
  rw [map_sub, hpq, sub_self]

end HolGerm
end Oka
