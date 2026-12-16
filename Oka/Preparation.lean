module

public import Oka.Polynomial
public import Oka.Taylor

@[expose] public section
/-! Weierstrass preparation with a finite-dimensional parameter space.
The proof solves a contraction on a small product neighbourhood. -/

noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka.Preparation
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open TopologicalSpace BoundedHolomorphic

omit [NormedSpace ℂ V] in
theorem exists_uniform_small_base (E : V × ℂ → ℂ) (r : ℝ)
    (hc : ∀ y ∈ closedBall (0 : ℂ) r, ContinuousAt E (0, y))
    (hz : ∀ y ∈ closedBall (0 : ℂ) r, E (0, y) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ z ∈ ball (0 : V) R ×ˢ closedBall (0 : ℂ) r, ‖E z‖ < ε := by
  let W : Set (V × ℂ) := interior {z | ‖E z‖ < ε}
  have hw : ({0} : Set V) ×ˢ closedBall (0 : ℂ) r ⊆ W := by
    rintro ⟨x, y⟩ ⟨rfl, hy⟩
    exact mem_interior_iff_mem_nhds.mpr ((hc y hy).norm.eventually_lt_const (by simpa [hz y hy] using hε))
  obtain ⟨U, V, hU, hV, h0U, hrV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) r) isOpen_interior hw
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0U (mem_singleton 0)))
  exact ⟨R, hR, fun z hz => interior_subset (hUV ⟨hRU hz.1, hrV hz.2⟩)⟩

theorem exists_contracting_polydisc
    (F : V × ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (n : ℕ)
    (hc : ∀ᶠ y in 𝓝 (0 : ℂ), F (0, y) = y ^ n) (D : ℝ) (hD : 0 < D) :
    ∃ (R : ℝ) (_hR : 0 < R) (r : ℝ) (hr : 0 < r) (f : Hol V R r),
      cylinder V R r ⊆ ball (0 : V × ℂ) D ∧
      (∀ z ∈ cylinder V R r, f.function z = F z) ∧
      (2 / r) ^ n * ‖yCoordinate hr ^ n - f‖ < 1 := by
  obtain ⟨a, ha, hfa⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  obtain ⟨b, hb, hcb⟩ := Metric.eventually_nhds_iff_ball.mp hc
  let δ := min (min a b) D
  have hδ : 0 < δ := lt_min (lt_min ha hb) hD
  have hFδ : AnalyticOnNhd ℂ F (ball 0 δ) := fun z hz => hfa z (ball_subset_ball ((min_le_left _ _).trans (min_le_left a b)) hz)
  have hcδ : ∀ y ∈ ball (0 : ℂ) δ, F (0, y) = y ^ n :=
    fun y hy => hcb y (ball_subset_ball ((min_le_left _ _).trans (min_le_right a b)) hy)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrd : r < δ := half_lt_self hδ
  let E : V × ℂ → ℂ := fun z => z.2 ^ n - F z
  have hmem (y : ℂ) (hy : y ∈ closedBall 0 r) : (0, y) ∈ ball (0 : V × ℂ) δ := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg y)]
    exact (mem_closedBall_zero_iff.mp hy).trans_lt hrd
  have hEc : ∀ y ∈ closedBall (0 : ℂ) r, ContinuousAt E (0, y) :=
    fun y hy => (continuous_snd.pow n).continuousAt.sub (hFδ _ (hmem y hy)).continuousAt
  have hEz : ∀ y ∈ closedBall (0 : ℂ) r, E (0, y) = 0 := by
    intro y hy
    simp only [E, hcδ y (closedBall_subset_ball hrd hy), sub_self]
  let K : ℝ := (2 / r) ^ n
  have hK : 0 < K := pow_pos (div_pos (by norm_num) hr) _
  let ε : ℝ := (1 / 2) / K
  have hε : 0 < ε := div_pos (by norm_num) hK
  obtain ⟨d, hd, hEd⟩ := exists_uniform_small_base E r hEc hEz hε
  let R := min d (δ / 2)
  have hR : 0 < R := lt_min hd (half_pos hδ)
  have hpoly : cylinder V R r ⊆ ball (0 : V × ℂ) δ := by
    intro z hz
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt ((mem_ball_zero_iff.mp hz.1).trans_le (min_le_right _ _) |>.trans hrd)
      ((mem_ball_zero_iff.mp hz.2).trans hrd)
  have hER : ∀ z ∈ cylinder V R r, ‖E z‖ ≤ ε := by
    intro z hz
    exact (hEd z ⟨ball_subset_ball (min_le_left _ _) hz.1, ball_subset_closedBall hz.2⟩).le
  have hbound : ∀ z ∈ cylinder V R r, ‖F z‖ ≤ r ^ n + ε := by
    intro z hz
    have he : F z = z.2 ^ n - E z := by dsimp [E]; ring
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz.2).le n) (hER z hz)
  let f : Hol V R r := ofFun F (hFδ.mono hpoly) (r ^ n + ε) hbound
  have hfpoint (z : V × ℂ) (hz : z ∈ cylinder V R r) : f.function z = F z :=
    ofFun_apply _ _ _ _ hz
  have heNorm : ‖yCoordinate hr ^ n - f‖ ≤ ε := by
    change ‖(yCoordinate hr ^ n - f).val‖ ≤ ε
    apply (BoundedContinuousFunction.norm_le hε.le).mpr
    intro z
    have hz : (z : V × ℂ) ∈ cylinder V R r := z.property
    rw [← function_apply (yCoordinate hr ^ n - f) z,
      function_sub (U := polydisc V R r) _ _ hz, function_pow (U := polydisc V R r) _ _ hz,
      yCoordinate_apply hr hz, hfpoint z hz]
    exact hER z hz
  have hs : (2 / r) ^ n * ‖yCoordinate hr ^ n - f‖ < 1 := by
    calc
      _ ≤ K * ε := mul_le_mul_of_nonneg_left heNorm hK.le
      _ = 1 / 2 := by dsimp [ε]; field_simp
      _ < 1 := by norm_num
  exact ⟨R, hR, r, hr, f,
    hpoly.trans (ball_subset_ball (min_le_right _ _)), hfpoint, hs⟩

theorem normalized_preparation_germ [FiniteDimensional ℂ V]
    (F : V × ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (n : ℕ)
    (hc : ∀ᶠ y in 𝓝 (0 : ℂ), F (0, y) = y ^ n) :
    ∃ q : V × ℂ → ℂ, ∃ c : V → ℕ → ℂ,
      AnalyticAt ℂ q 0 ∧ q 0 = 1 ∧
      (∀ i, AnalyticAt ℂ (fun x => c x i) 0) ∧ (∀ i, c 0 i = 0) ∧
      ∀ᶠ z in 𝓝 (0 : V × ℂ),
        F z * q z = z.2 ^ n + ∑ i ∈ Finset.range n, c z.1 i * z.2 ^ i := by

  obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff_ball.mp hc
  obtain ⟨R, hR, r, hr, f, hsub, hfpoint, hs⟩ := exists_contracting_polydisc F hF n hc δ hδ
  have hcentral (y : ℂ) (hy : y ∈ ball (0 : ℂ) r) : f.function (0, y) = y ^ n := by
    have hz : ((0 : V), y) ∈ cylinder V R r := ⟨mem_ball_self hR, hy⟩
    have hb := hsub hz
    rw [mem_ball, dist_zero_right, Prod.norm_def] at hb
    exact (hfpoint _ hz).trans (hδc y (mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt hb)))
  obtain ⟨q, c, hqc, hca, hcz, he⟩ :=
    exists_normalized_division hR hr n f hcentral hs
  have h0 : (0 : V × ℂ) ∈ cylinder V R r := ⟨mem_ball_self hR, mem_ball_self hr⟩
  refine ⟨q.function, c, q.analytic 0 h0, hqc 0 (mem_ball_self hr),
    fun i => hca i 0 (mem_ball_self hR), hcz, ?_⟩
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds h0] with z hz
  simpa only [hfpoint z hz] using he z hz

def monicCoefficients (c : V → ℕ → ℂ) (n : ℕ) (x : V) (i : ℕ) : ℂ :=
  if i = n then 1 else c x i

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem monicCoefficients_eval (c : V → ℕ → ℂ) (n : ℕ) (x : V) (y : ℂ) :
    (coefficientPolynomial (monicCoefficients c n) (n + 1) x).eval y =
      y ^ n + ∑ i ∈ Finset.range n, c x i * y ^ i := by
  rw [coefficientPolynomial_eval_sum, Finset.sum_range_succ]
  simp only [monicCoefficients, ite_true, one_mul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hi))]

structure GermPreparation (f : V × ℂ → ℂ) where
  degree : ℕ
  coefficient : V → ℕ → ℂ
  coefficient_analytic : ∀ i, AnalyticAt ℂ (fun x => coefficient x i) 0
  leading_one : ∀ x, coefficient x degree = 1
  lower_zero : ∀ i < degree, coefficient 0 i = 0
  unit : V × ℂ → ℂ
  unit_analytic : AnalyticAt ℂ unit 0
  unit_nonzero : unit 0 ≠ 0
  factorization : ∀ᶠ z in 𝓝 (0 : V × ℂ),
    f z = unit z * (coefficientPolynomial coefficient (degree + 1) z.1).eval z.2

theorem exists_germPreparation [FiniteDimensional ℂ V]
    (f : V × ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hn : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f (0, y) = 0) : Nonempty (GermPreparation f) := by
  have hs : AnalyticAt ℂ (fun y : ℂ => f (0, y)) 0 :=
    hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨n, v, hv, hv0, he⟩ := hs.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have he' : ∀ᶠ y in 𝓝 (0 : ℂ), f (0, y) = y ^ n * v y := by
    simpa only [sub_zero, smul_eq_mul] using he
  let F : V × ℂ → ℂ := fun z => f z / v z.2
  have hvc : AnalyticAt ℂ (fun z : V × ℂ => v z.2) 0 :=
    hv.comp_of_eq analyticAt_snd rfl
  have hF : AnalyticAt ℂ F 0 := hf.div hvc hv0
  have hc : ∀ᶠ y in 𝓝 (0 : ℂ), F (0, y) = y ^ n := by
    filter_upwards [he', hv.continuousAt.eventually_ne hv0] with y hy hyn
    dsimp [F]
    rw [hy, mul_div_cancel_right₀ _ hyn]
  obtain ⟨q, c, hq, hq0, hca, hcz, hprod⟩ := normalized_preparation_germ (V := V) F hF n hc
  let u : V × ℂ → ℂ := fun z => v z.2 / q z
  have hqn : q 0 ≠ 0 := by rw [hq0]; exact one_ne_zero
  refine ⟨{
    degree := n
    coefficient := monicCoefficients c n
    coefficient_analytic := ?_
    leading_one := by intro x; simp [monicCoefficients]
    lower_zero := ?_
    unit := u
    unit_analytic := hvc.div hq hqn
    unit_nonzero := div_ne_zero hv0 hqn
    factorization := ?_ }⟩
  · intro i
    by_cases hi : i = n
    · simpa only [monicCoefficients, ite_eq_left hi] using
        (show AnalyticAt ℂ (fun _ : V => (1 : ℂ)) 0 from analyticAt_const)
    · simpa only [monicCoefficients, ite_eq_right hi] using hca i
  · intro i hi
    simp only [monicCoefficients, ite_eq_right (Nat.ne_of_lt hi), hcz i]
  · filter_upwards [hprod, hvc.continuousAt.eventually_ne hv0,
      hq.continuousAt.eventually_ne hqn] with z hz hvz hqz
    rw [monicCoefficients_eval, ← hz]
    dsimp [F, u]
    field_simp

theorem germ_division_unique [FiniteDimensional ℂ V]
    (P q : V × ℂ → ℂ) (hP : AnalyticAt ℂ P 0) (hq : AnalyticAt ℂ q 0)
    (n : ℕ) (hc : ∀ᶠ y in 𝓝 (0 : ℂ), P (0, y) = y ^ n)
    (c : V → ℕ → ℂ)
    (he : ∀ᶠ z in 𝓝 (0 : V × ℂ),
      P z * q z = ∑ i ∈ Finset.range n, c z.1 i * z.2 ^ i) :
    ∀ᶠ z in 𝓝 (0 : V × ℂ), q z = 0 := by
  have hb : ∀ᶠ z in 𝓝 (0 : V × ℂ), ‖q z‖ < ‖q 0‖ + 1 :=
    hq.continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨D, hD, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp
    (hq.eventually_analyticAt.and (hb.and he))
  obtain ⟨R, hR, r, hr, p, hsub, hp, hs⟩ :=
    exists_contracting_polydisc P hP n hc D hD
  have hqa : AnalyticOnNhd ℂ q (cylinder V R r) :=
    fun z hz => (hlocal z (hsub hz)).1
  have hqb : ∀ z ∈ cylinder V R r, ‖q z‖ ≤ ‖q 0‖ + 1 :=
    fun z hz => (hlocal z (hsub hz)).2.1.le
  let a : Hol V R r := ofFun q hqa (‖q 0‖ + 1) hqb
  have ha (z) (hz : z ∈ cylinder V R r) : a.function z = q z :=
    ofFun_apply _ _ _ _ hz
  let Q := tailOperator (V := V) (R := R) hr n
  let m : Hol V R r := yCoordinate hr ^ n
  let e : Hol V R r := m - p
  have hQ : Q (p * a) = 0 := by
    apply tailOperator_eq_zero_of_polynomial (V := V) hr (p * a) n c
    intro z hz
    rw [function_mul (U := polydisc V R r) _ _ hz, hp z hz, ha z hz]
    exact (hlocal z (hsub hz)).2.2
  have hm : Q (m * a) = a := tailOperator_mul_pow (V := V) hr n a
  have hfix : a = Q (e * a) := by
    change a = Q ((m - p) * a)
    rw [sub_mul, map_sub, hm, hQ, sub_zero]
  have hsmall : ‖Q‖ * ‖e‖ < 1 :=
    (mul_le_mul_of_nonneg_right (norm_tailOperator_le (V := V) hr n) (norm_nonneg _)).trans_lt hs
  have hbound : ‖a‖ ≤ (‖Q‖ * ‖e‖) * ‖a‖ := calc
    ‖a‖ = ‖Q (e * a)‖ := congrArg norm hfix
    _ ≤ ‖Q‖ * ‖e * a‖ := Q.le_opNorm _
    _ ≤ ‖Q‖ * (‖e‖ * ‖a‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q)
    _ = (‖Q‖ * ‖e‖) * ‖a‖ := (mul_assoc _ _ _).symm
  have haz : a = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg a])
  have hnhds : cylinder V R r ∈ 𝓝 (0 : V × ℂ) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hR, mem_ball_self hr⟩
  filter_upwards [hnhds] with z hz
  rw [← ha z hz, haz, function_zero (U := polydisc V R r) hz]

end Oka.Preparation
