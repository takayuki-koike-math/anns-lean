module

public import Oka.Induction
public import Oka.RootTests

/-! Roots of a distinguished polynomial stay near the chosen point.
The coefficient estimate is adapted from Round84, LocalExtension/MonicRootLocalization. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open Metric HolGerm

def lowerCoefficientMass {B : Type*} (c : B → ℕ → ℂ) : ℕ → B → ℝ
  | 0, _ => 0
  | n + 1, x => lowerCoefficientMass c n x + ‖c x n‖

theorem lowerCoefficientMass_eq_sum {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) :
    lowerCoefficientMass c n x = ∑ i ∈ Finset.range n, ‖c x i‖ := by
  induction n with
  | zero => simp [lowerCoefficientMass]
  | succ n ih => simp only [lowerCoefficientMass, Finset.sum_range_succ, ih]

theorem lowerCoefficientMass_nonneg {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) : 0 ≤ lowerCoefficientMass c n x := by
  rw [lowerCoefficientMass_eq_sum]
  exact Finset.sum_nonneg (fun i _ => norm_nonneg _)

/-- Only continuity of the finitely many relevant coefficients is used. -/
theorem continuousAt_lowerCoefficientMass {B : Type*} [TopologicalSpace B]
    (c : B → ℕ → ℂ) (n : ℕ) (x : B)
    (hc : ∀ i < n, ContinuousAt (fun z => c z i) x) :
    ContinuousAt (lowerCoefficientMass c n) x := by
  induction n with
  | zero => exact continuousAt_const
  | succ n ih =>
    exact (ih (fun i hi => hc i (by omega))).add (hc n (by omega)).norm

theorem lowerCoefficientMass_eq_zero {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (hc : ∀ i < n, c x i = 0) :
    lowerCoefficientMass c n x = 0 := by
  rw [lowerCoefficientMass_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hc i (Finset.mem_range.mp hi), norm_zero]

/-- Evaluation of the actual recursive coefficientPolynomial. -/
theorem norm_coefficientPolynomial_eval_le_mass_mul {B : Type*}
    (c : B → ℕ → ℂ) (n : ℕ) (x : B) (y : ℂ) (M : ℝ)
    (hM : ∀ i < n, ‖y‖ ^ i ≤ M) :
    ‖(coefficientPolynomial c n x).eval y‖ ≤ lowerCoefficientMass c n x * M := by
  rw [coefficientPolynomial_eval_sum, lowerCoefficientMass_eq_sum]
  calc
    ‖∑ i ∈ Finset.range n, c x i * y ^ i‖ ≤
        ∑ i ∈ Finset.range n, ‖c x i * y ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range n, ‖c x i‖ * ‖y‖ ^ i := by
      simp only [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ Finset.range n, ‖c x i‖ * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hM i (Finset.mem_range.mp hi)) (norm_nonneg _)
    _ = (∑ i ∈ Finset.range n, ‖c x i‖) * M := (Finset.sum_mul _ _ _).symm

/-- A simple quantitative sufficient condition for every root to lie in
|y| < b. The cases |y| ≤ 1 and |y| ≥ 1 avoid any choice of roots. -/
theorem norm_root_lt_of_lowerCoefficientMass_lt {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (htop : c x κ = 1)
    (b : ℝ) (hb : 0 < b)
    (hmass : lowerCoefficientMass c κ x < min (b ^ κ) 1)
    (y : ℂ) (hy : (coefficientPolynomial c (κ + 1) x).eval y = 0) :
    ‖y‖ < b := by
  have hzero : (coefficientPolynomial c κ x).eval y + y ^ κ = 0 := by
    simpa only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, htop, one_mul] using hy
  have heq : (coefficientPolynomial c κ x).eval y = -(y ^ κ) :=
    eq_neg_iff_add_eq_zero.mpr hzero
  have hn : ‖(coefficientPolynomial c κ x).eval y‖ = ‖y‖ ^ κ := by
    rw [heq, norm_neg, norm_pow]
  by_contra! hby
  rcases le_total ‖y‖ 1 with hy1 | h1y
  · have hbound := norm_coefficientPolynomial_eval_le_mass_mul c κ x y 1
      (fun i _ => pow_le_one₀ (norm_nonneg y) hy1)
    rw [hn, mul_one] at hbound
    have hpower : b ^ κ ≤ ‖y‖ ^ κ := pow_le_pow_left₀ hb.le hby κ
    exact (not_lt_of_ge (hpower.trans hbound)) (hmass.trans_le (min_le_left _ _))
  · have hbound := norm_coefficientPolynomial_eval_le_mass_mul c κ x y (‖y‖ ^ κ)
      (fun i hi => pow_le_pow_right₀ h1y hi.le)
    rw [hn] at hbound
    have hpositive : 0 < ‖y‖ ^ κ := pow_pos (hb.trans_le hby) _
    have hlt : lowerCoefficientMass c κ x * ‖y‖ ^ κ < ‖y‖ ^ κ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right
        (hmass.trans_le (min_le_right _ _)) hpositive
    exact (not_lt_of_ge hbound) hlt


def model (q : V × ℂ) (p : (HolGerm V)[X]) (x : V) : ℂ[X] :=
  (coefficientPolynomial (coefficientFunction p) (p.natDegree+1) (x - q.1)).comp (X - C q.2)

def onProd (P : V → ℂ[X]) (z : V × ℂ) := (P z.1).eval z.2

theorem model_value (q : V × ℂ) (p : (HolGerm V)[X]) :
    onProd (model q p) = fun z => polynomialFunction p (p.natDegree+1) (z - q) := by
  funext z
  simp [onProd, model, eval_comp, polynomialFunction]

theorem model_analytic (q : V × ℂ) (p : (HolGerm V)[X]) :
    AnalyticAt ℂ (onProd (model q p)) q := by
  rw [model_value]
  exact (polynomialFunction_analytic p _).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self q)

theorem model_germ (q : V × ℂ) (p : (HolGerm V)[X]) :
    germAt (onProd (model q p)) q (model_analytic q p) = polynomial p := by
  rw [← polynomialFunction_germ p (p.natDegree+1) (degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun z => by simp only [model_value, add_sub_cancel_right])

omit [NormedSpace ℂ V] in
theorem extend_fibre_eq {P Q : V → ℂ[X]} {q : V × ℂ}
    (h : onProd P =ᶠ[𝓝 q] onProd Q) : ∀ᶠ x in 𝓝 q.1, P x = Q x := by
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds q.1 hδ] with x hx
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (infinite_of_mem_nhds q.2 (ball_mem_nhds _ hδ)).mono
  intro y hy
  rw [Set.mem_ofPred_eq, IsRoot.def, eval_sub, sub_eq_zero]
  apply hh (x,y)
  rw [mem_ball, Prod.dist_eq]
  exact max_lt hx hy

theorem roots_near (q : V × ℂ) (p : (HolGerm V)[X]) (hp : p.Monic)
    (hc : p.map HolGerm.value = X ^ p.natDegree)
    {F : V × ℂ → Prop} (hF : ∀ᶠ z in 𝓝 q, F z) :
    ∀ᶠ x in 𝓝 q.1, ∀ y : ℂ, (model q p x).eval y = 0 → F (x,y) := by
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff_ball.mp hF
  let c := coefficientFunction p
  let d := p.natDegree
  have hC (i : ℕ) : ContinuousAt (fun x => c x i) 0 :=
    (p.coeff i).representative_analytic.continuousAt
  have h0 (i : ℕ) (hi : i < d) : c 0 i = 0 := by
    have he : c 0 i = HolGerm.value (p.coeff i) :=
      congrArg Germ.value (p.coeff i).representative_germ
    rw [he, ← coeff_map, hc, coeff_X_pow]
    simp [show i ≠ p.natDegree from hi.ne]
  have hmass0 : lowerCoefficientMass c d 0 = 0 := lowerCoefficientMass_eq_zero c d 0 h0
  have hsmall : ∀ᶠ x in 𝓝 (0 : V), lowerCoefficientMass c d x < min (δ ^ d) 1 := by
    refine Filter.Tendsto.eventually (p := fun t : ℝ => t < min (δ ^ d) 1)
      (continuousAt_lowerCoefficientMass c d 0 (fun i _ => hC i)) (gt_mem_nhds ?_)
    rw [hmass0]
    exact lt_min (pow_pos hδ _) zero_lt_one
  have htop : ∀ᶠ x in 𝓝 (0 : V), c x d = 1 := by
    apply Germ.coe_eq.mp
    exact (p.coeff d).representative_germ.trans
      (congrArg Subtype.val (show p.coeff d = 1 from hp))
  have ht : Tendsto (fun x : V => x - q.1) (𝓝 q.1) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self] using
      (show ContinuousAt (fun x : V => x - q.1) q.1 from continuousAt_id.sub continuousAt_const)
  filter_upwards [ht.eventually hsmall, ht.eventually htop, ball_mem_nhds q.1 hδ]
    with x hx htx hball y hy
  apply hh (x, y)
  rw [mem_ball, Prod.dist_eq]
  refine max_lt hball ?_
  change dist y q.2 < δ
  rw [dist_eq_norm]
  apply norm_root_lt_of_lowerCoefficientMass_lt c d _ htx δ hδ hx
  simpa only [model, eval_comp, eval_sub, eval_X, eval_C] using hy

end Oka.Second
