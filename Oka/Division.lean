module

public import Oka.Preparation

@[expose] public section
/-! Weierstrass division and local factorization of monic polynomials. -/

noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka.HolGerm
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

open Preparation

/-- Weierstrass division of an arbitrary analytic germ by a distinguished polynomial.
The contraction used for preparation works also with a prescribed right hand side. -/
theorem distinguished_division (p : (HolGerm V)[X]) (hp : p.Monic)
    (hc : p.map value = X ^ p.natDegree) (g : HolGerm (V × ℂ)) :
    ∃ r : (HolGerm V)[X], r.degree < (p.natDegree : WithBot ℕ) ∧
      ∃ q : HolGerm (V × ℂ), g = polynomial r + polynomial p * q := by
  let n := p.natDegree
  have hN : p.degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    (degree_eq_natDegree hp.ne_zero).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  let P := polynomialFunction p (n + 1)
  have hPc : ∀ᶠ y in 𝓝 (0 : ℂ), P (0, y) = y ^ n := Eventually.of_forall (fun y => by
    dsimp [P, n]
    rw [polynomialFunction_center p _ hN, hc, eval_pow, eval_X])
  let G := g.representative
  have hG : AnalyticAt ℂ G 0 := g.representative_analytic
  have hb : ∀ᶠ z in 𝓝 (0 : V × ℂ), ‖G z‖ < ‖G 0‖ + 1 :=
    hG.continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨D, hD, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp (hG.eventually_analyticAt.and hb)
  obtain ⟨R, hR, r, hr, f, hsub, hf, hs⟩ :=
    exists_contracting_polydisc P (polynomialFunction_analytic p _) n hPc D hD
  let _ := boundedHolomorphicComplete (polydisc V R r)
  have hga : AnalyticOnNhd ℂ G (polydisc V R r) := fun z hz => (hlocal z (hsub hz)).1
  have hgb : ∀ z ∈ polydisc V R r, ‖G z‖ ≤ ‖G 0‖ + 1 := fun z hz => (hlocal z (hsub hz)).2.le
  let b := BoundedHolomorphic.ofFun G hga _ hgb
  let Q := tailOperator (V := V) (R := R) hr n
  let m : Hol V R r := yCoordinate hr ^ n
  have small : ‖Q‖ * ‖m - f‖ < 1 :=
    (mul_le_mul_of_nonneg_right (norm_tailOperator_le (V := V) (R := R) hr n)
      (norm_nonneg (m - f))).trans_lt hs
  obtain ⟨q, a, he, ha⟩ := exists_division_of_contraction Q m (m - f) b
    (tailOperator_mul_pow hr n) small
  rw [sub_sub_cancel] at he
  let c (i : ℕ) := ofFun (tailCoefficient a i) (tailCoefficient_analytic hr a i 0 (mem_ball_self hR))
  refine ⟨finiteCoefficientPolynomial c n, finiteCoefficientPolynomial_degree_lt c n,
    ofFun q.function (q.analytic 0 ⟨mem_ball_self hR, mem_ball_self hr⟩), ?_⟩
  apply Subtype.ext
  change g.val = evalLast (finiteCoefficientPolynomial c n) +
    (polynomial p).val * (q.function : Germ (𝓝 (0 : V × ℂ)) ℂ)
  rw [← g.representative_germ, ← congrArg Subtype.val (polynomialFunction_germ p _ hN),
    finite_polynomial_evalLast c (fun x i => tailCoefficient a i x) n (fun _ _ => rfl)]
  apply Germ.coe_eq.mpr
  have h0 : (0 : V × ℂ) ∈ cylinder V R r := ⟨mem_ball_self hR, mem_ball_self hr⟩
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds h0] with z hz
  change G z = (coefficientPolynomial (fun x i => tailCoefficient a i x) n z.1).eval z.2 +
    P z * q.function z
  have hbg : b.function z = G z := BoundedHolomorphic.ofFun_apply G hga _ hgb hz
  rw [← hbg, he, BoundedHolomorphic.function_add _ _ hz, BoundedHolomorphic.function_mul _ _ hz,
    hf z hz, remainder_polynomial hr n a ha hz, coefficientPolynomial_eval_sum, add_comm]

theorem distinguished_remainder_zero
    (p r : (HolGerm V)[X]) (n : ℕ)
    (hp : p.degree < ((n + 1 : ℕ) : WithBot ℕ))
    (hc : p.map HolGerm.value = X ^ n)
    (hr : r.degree < (n : WithBot ℕ)) (hd : polynomial p ∣ polynomial r) : r = 0 := by
  obtain ⟨q, hq⟩ := hd
  let P := polynomialFunction p (n + 1)
  have hP : AnalyticAt ℂ P 0 := polynomialFunction_analytic p (n + 1)
  have hPc : ∀ᶠ y in 𝓝 (0 : ℂ), P (0, y) = y ^ n :=
    Eventually.of_forall (fun y => by
      dsimp [P]
      rw [polynomialFunction_center p (n + 1) hp, hc, eval_pow, eval_X])
  have he : ∀ᶠ z in 𝓝 (0 : V × ℂ),
      P z * q.representative z = polynomialFunction r n z := by
    apply Germ.coe_eq.mp
    change ((P : Germ (𝓝 (0 : V × ℂ)) ℂ) *
      (q.representative : Germ (𝓝 (0 : V × ℂ)) ℂ)) = _
    rw [q.representative_germ]
    have hpg := congrArg Subtype.val (polynomialFunction_germ p (n + 1) hp)
    have hrg := congrArg Subtype.val (polynomialFunction_germ r n hr)
    change (P : Germ (𝓝 (0 : V × ℂ)) ℂ) = (polynomial p).val at hpg
    change (polynomialFunction r n : Germ (𝓝 (0 : V × ℂ)) ℂ) = (polynomial r).val at hrg
    rw [hpg, hrg]
    exact (congrArg Subtype.val hq).symm
  have hzero := Preparation.germ_division_unique P q.representative hP
    q.representative_analytic n hPc (coefficientFunction r)
    (he.mono (fun z hz => hz.trans (coefficientPolynomial_eval_sum _ _ _ _)))
  have hqzero : q = 0 := by
    apply Subtype.ext
    rw [← q.representative_germ]
    exact Germ.coe_eq.mpr hzero
  apply (polynomial_eq_zero_iff r).mp
  rw [hq, hqzero, mul_zero]

theorem distinguished_dvd_iff
    (p a : (HolGerm V)[X]) (hp : p.Monic)
    (hc : p.map HolGerm.value = X ^ p.natDegree) :
    polynomial p ∣ polynomial a ↔ p ∣ a := by
  constructor
  · intro ha
    apply (modByMonic_eq_zero_iff_dvd hp).mp
    apply distinguished_remainder_zero p (a %ₘ p) p.natDegree
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))) hc
      (by simpa only [degree_eq_natDegree hp.ne_zero] using degree_modByMonic_lt a hp)
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul]
    exact dvd_sub ha (dvd_mul_right _ _)
  · exact map_dvd polynomial

theorem prepared_polynomial_factor (f : V × ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hn : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f (0, y) = 0) :
    ∃ (p : (HolGerm V)[X]) (u : (HolGerm (V × ℂ))),
      p.Monic ∧ p.map HolGerm.value = X ^ p.natDegree ∧
      IsUnit u ∧ ofFun f hf = u * polynomial p := by
  obtain ⟨P⟩ := Preparation.exists_germPreparation f hf hn
  let a (i : ℕ) : (HolGerm V) :=
    HolGerm.ofFun (fun x => P.coefficient x i) (P.coefficient_analytic i)
  let p := finiteCoefficientPolynomial a (P.degree + 1)
  have hatop : a P.degree = 1 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall P.leading_one
  obtain ⟨hp, hdegree⟩ := finiteCoefficientPolynomial_monic_degree a P.degree hatop
  change p.natDegree = P.degree at hdegree
  have hcentral : p.map HolGerm.value = X ^ P.degree := by
    rw [show p = finiteCoefficientPolynomial a (P.degree + 1) from rfl,
      finiteCoefficientPolynomial_map]
    ext i : 2
    rw [finiteCoefficientPolynomial_coeff, coeff_X_pow]
    change (if i < P.degree + 1 then P.coefficient 0 i else 0) = if i = P.degree then 1 else 0
    by_cases hi : i = P.degree
    · subst i; simp [P.leading_one]
    · by_cases hlt : i < P.degree
      · simp [show i < P.degree + 1 by omega, hi, P.lower_zero i hlt]
      · simp [show ¬ i < P.degree + 1 by omega, hi]
  let u := ofFun P.unit P.unit_analytic
  have hu : IsUnit u := isUnit_of_value_ne_zero u P.unit_nonzero
  refine ⟨p, u, hp, by simpa only [hdegree] using hcentral, hu, ?_⟩
  apply Subtype.ext
  change (f : Germ (𝓝 (0 : V × ℂ)) ℂ) =
    (P.unit : Germ (𝓝 (0 : V × ℂ)) ℂ) * HolGerm.evalLast p
  rw [HolGerm.finite_polynomial_evalLast a P.coefficient (P.degree + 1) (fun _ _ => rfl)]
  exact Germ.coe_eq.mpr P.factorization

theorem monic_local_factor (p : (HolGerm V)[X]) (hp : p.Monic) :
    ∃ Q H : (HolGerm V)[X],
      Q.Monic ∧ Q.map HolGerm.value = X ^ Q.natDegree ∧
      H.Monic ∧ IsUnit (polynomial H) ∧ p = Q * H ∧
      Q.natDegree + H.natDegree = p.natDegree := by
  let N := p.natDegree + 1
  have hN : p.degree < (N : WithBot ℕ) := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  let f := polynomialFunction p N
  have hf : AnalyticAt ℂ f 0 := polynomialFunction_analytic p N
  have hn : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f (0, y) = 0 := by
    intro hz
    have he : ∀ᶠ y in 𝓝 (0 : ℂ), (p.map HolGerm.value).eval y = 0 := by
      simpa only [f, polynomialFunction_center p N hN] using hz
    have hzpoly : p.map HolGerm.value = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds (0 : ℂ) he)
    exact (hp.map HolGerm.value).ne_zero hzpoly
  obtain ⟨Q, u, hQ, hQc, hu, he⟩ := prepared_polynomial_factor f hf hn
  rw [show ofFun f hf = polynomial p from polynomialFunction_germ p N hN] at he
  have hd : polynomial Q ∣ polynomial p := by
    rw [he, mul_comm]; exact dvd_mul_right _ _
  obtain ⟨H, hPH⟩ :=
    (distinguished_dvd_iff Q p hQ hQc).mp hd
  have hH : H.Monic := hQ.of_mul_monic_left (hPH ▸ hp)
  have hQu : polynomial Q ≠ 0 := fun h => hQ.ne_zero ((polynomial_eq_zero_iff Q).mp h)
  have hHu : polynomial H = u := by
    apply mul_left_cancel₀ hQu
    rw [← map_mul, ← hPH, he, mul_comm u]
  refine ⟨Q, H, hQ, hQc, hH, hHu.symm ▸ hu, hPH, ?_⟩
  rw [hPH, natDegree_mul hQ.ne_zero hH.ne_zero]

end Oka.HolGerm
