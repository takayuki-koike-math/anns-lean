module

public import Oka.Slope

@[expose] public section
/-! Taylor coefficients and the bounded linear tail operator in the final variable.
Its iterates give the norm estimates needed for the contraction argument. -/

noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka.Preparation
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open TopologicalSpace BoundedHolomorphic

def polydisc (V : Type) [NormedAddCommGroup V] (R r : ℝ) : Opens (V × ℂ) :=
  ⟨cylinder V R r, isOpen_ball.prod isOpen_ball⟩

abbrev Hol (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (R r : ℝ) := BoundedHolomorphic (polydisc V R r)

theorem hol_slice_analytic {R r : ℝ} (f : Hol V R r) {x : V} (hx : x ∈ ball 0 R) :
    AnalyticOnNhd ℂ (fun y => f.function (x, y)) (ball 0 r) :=
  f.analytic.comp (analyticOnNhd_const.prod analyticOnNhd_id) (fun _ hy => ⟨hx, hy⟩)

def slope [FiniteDimensional ℂ V] {R r : ℝ} (hr : 0 < r)
    (f : Hol V R r) : Hol V R r :=
  ofFun (ySlope f.function) (analyticOnNhd_ySlope (V := V) hr _ f.analytic) ((2 / r) * ‖f‖)
    (fun z hz => norm_dslope_le_of_bound hr (hol_slice_analytic f hz.1)
      (fun y hy => f.norm_apply_le ⟨(z.1, y), hz.1, hy⟩) hz.2)

theorem slope_apply [FiniteDimensional ℂ V] {R r : ℝ} (hr : 0 < r)
    (f : Hol V R r) {z : V × ℂ} (hz : z ∈ cylinder V R r) :
    (slope (V := V) hr f).function z = ySlope f.function z :=
  ofFun_apply _ _ _ _ hz

theorem norm_slope_le [FiniteDimensional ℂ V] {R r : ℝ} (hr : 0 < r)
    (f : Hol V R r) : ‖slope (V := V) hr f‖ ≤ (2 / r) * ‖f‖ :=
  ofFun_norm_le _ _ _ (by positivity) _

def slopeLinearMap [FiniteDimensional ℂ V] {R r : ℝ} (hr : 0 < r) :
    Hol V R r →ₗ[ℂ] Hol V R r where
  toFun := slope (V := V) hr
  map_add' f g := by
    apply BoundedHolomorphic.ext
    intro z hz
    rw [slope_apply (V := V) hr _ hz, function_add _ _ hz,
      slope_apply (V := V) hr _ hz, slope_apply (V := V) hr _ hz, function_add_all]
    exact dslope_add _ _ ((hol_slice_analytic f hz.1) 0 (mem_ball_self hr)).differentiableAt
      ((hol_slice_analytic g hz.1) 0 (mem_ball_self hr)).differentiableAt z.2
  map_smul' c f := by
    apply BoundedHolomorphic.ext
    intro z hz
    rw [slope_apply (V := V) hr _ hz, function_smul_all, function_smul_all]
    change dslope (c • (fun y => f.function (z.1, y))) 0 z.2 = c • _
    rw [slope_apply (V := V) hr _ hz]
    exact dslope_smul c _ ((hol_slice_analytic f hz.1) 0 (mem_ball_self hr)).differentiableAt z.2

def slopeOperator [FiniteDimensional ℂ V] {R r : ℝ} (hr : 0 < r) :
    Hol V R r →L[ℂ] Hol V R r :=
  (slopeLinearMap (V := V) hr).mkContinuous (2 / r) (norm_slope_le (V := V) hr)

theorem norm_slopeOperator_le [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) : ‖slopeOperator (V := V) (R := R) hr‖ ≤ 2 / r :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

def tailOperator [FiniteDimensional ℂ V] {R r : ℝ} (hr : 0 < r) :
    ℕ → (Hol V R r →L[ℂ] Hol V R r)
  | 0 => ContinuousLinearMap.id ℂ _
  | n + 1 => (tailOperator hr n).comp (slopeOperator (V := V) hr)

theorem tailOperator_apply [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) (n : ℕ) (f : Hol V R r) {z : V × ℂ}
    (hz : z ∈ cylinder V R r) :
    (tailOperator (V := V) hr n f).function z = (ySlope^[n] f.function) z := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change (tailOperator (V := V) hr n (slope (V := V) hr f)).function z = _
    rw [ih, Function.iterate_succ_apply]
    exact iterate_ySlope_congr hr (fun w hw => slope_apply (V := V) hr f hw) n hz

theorem norm_tailOperator_le [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) (n : ℕ) :
    ‖tailOperator (V := V) (R := R) hr n‖ ≤ (2 / r) ^ n := by
  induction n with
  | zero => simpa only [tailOperator, pow_zero] using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Hol V R r)
  | succ n ih =>
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ih (norm_slopeOperator_le (V := V) (R := R) hr) (norm_nonneg (slopeOperator (V := V) (R := R) hr)) (by positivity)).trans_eq
        (pow_succ _ n).symm)

def yCoordinate {R r : ℝ} (_hr : 0 < r) : Hol V R r :=
  ofFun Prod.snd analyticOnNhd_snd r (fun z hz =>
    le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz.2))

theorem yCoordinate_apply {R r : ℝ} (hr : 0 < r) {z : V × ℂ}
    (hz : z ∈ cylinder V R r) : (yCoordinate (R := R) hr).function z = z.2 :=
  ofFun_apply _ _ _ _ hz

theorem slope_mul_yCoordinate [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) (f : Hol V R r) :
    slope (V := V) hr (yCoordinate hr * f) = f := by
  apply BoundedHolomorphic.ext
  intro z hz
  rw [slope_apply (V := V) hr _ hz]
  have he : (fun y => (yCoordinate hr * f).function (z.1, y)) =ᶠ[𝓝 (0 : ℂ)]
      (fun y => y * f.function (z.1, y)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with y hy
    rw [function_mul (yCoordinate hr) f (show (z.1, y) ∈ polydisc V R r from ⟨hz.1, hy⟩),
      yCoordinate_apply hr (show (z.1, y) ∈ cylinder V R r from ⟨hz.1, hy⟩)]
  have hp : (yCoordinate hr * f).function z = z.2 * f.function z := by
    rw [function_mul _ _ hz, yCoordinate_apply hr hz]
  exact (dslope_congr_at_zero he hp).trans
    (dslope_mul_coordinate _ ((hol_slice_analytic f hz.1) 0 (mem_ball_self hr)).differentiableAt z.2)

theorem tailOperator_mul_pow [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) (n : ℕ) (f : Hol V R r) :
    tailOperator (V := V) hr n (yCoordinate hr ^ n * f) = f := by
  induction n with
  | zero => simp [tailOperator]
  | succ n ih =>
    change tailOperator (V := V) hr n (slope (V := V) hr (_ * f)) = f
    rw [pow_succ', mul_assoc, slope_mul_yCoordinate, ih]

theorem dslope_const (c : ℂ) : dslope (fun _ : ℂ => c) 0 = 0 := by
  funext y
  by_cases hy : y = 0
  · subst y; simp
  · simp [dslope_of_ne _ hy, slope_def_field]

theorem iterate_dslope_zero (n : ℕ) : (Function.swap dslope (0 : ℂ))^[n] (0 : ℂ → ℂ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; exact dslope_const 0

theorem iterate_dslope_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    (Function.swap dslope (0 : ℂ))^[n] (f + g) =
      (Function.swap dslope (0 : ℂ))^[n] f + (Function.swap dslope (0 : ℂ))^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have he : dslope (f + g) 0 = dslope f 0 + dslope g 0 :=
      funext (dslope_add f g hf.differentiableAt hg.differentiableAt)
    change (Function.swap dslope (0 : ℂ))^[n] (dslope (f + g) 0) = _
    rw [he, ih (hf.dslope 0) (hg.dslope 0)]

theorem iterate_dslope_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (n : ℕ) :
    (Function.swap dslope (0 : ℂ))^[n] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (Function.swap dslope (0 : ℂ))^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, iterate_dslope_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have has : AnalyticAt ℂ (∑ i ∈ s, f i) 0 :=
      Finset.analyticAt_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [iterate_dslope_add (hf a (Finset.mem_insert_self a s)) has,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem iterate_dslope_monomial_zero (c : ℂ) (n k : ℕ) (hk : k < n) :
    (Function.swap dslope (0 : ℂ))^[n] (fun y : ℂ => c * y ^ k) = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, Function.swap, dslope_const]
      exact iterate_dslope_zero n
    | succ k =>
      have he : (fun y : ℂ => c * y ^ (k + 1)) = (fun y : ℂ => y * (c * y ^ k)) := by
        funext y; ring
      rw [he]
      have hs : dslope (fun y : ℂ => y * (c * y ^ k)) 0 = (fun y => c * y ^ k) :=
        funext (dslope_mul_coordinate _ (analyticAt_const.mul (analyticAt_id.pow k)).differentiableAt)
      change (Function.swap dslope (0 : ℂ))^[n] (dslope _ 0) = _
      rw [hs]
      exact ih k (by omega)

theorem iterate_dslope_polynomial_zero (c : ℕ → ℂ) (n : ℕ) :
    (Function.swap dslope (0 : ℂ))^[n] (fun y => ∑ i ∈ Finset.range n, c i * y ^ i) = 0 := by
  have he : (fun y => ∑ i ∈ Finset.range n, c i * y ^ i) =
      ∑ i ∈ Finset.range n, (fun y : ℂ => c i * y ^ i) := by funext y; simp
  rw [he]
  rw [iterate_dslope_sum (Finset.range n) (fun i y => c i * y ^ i)
    (fun i _ => (analyticAt_const.mul (analyticAt_id.pow i) :
      AnalyticAt ℂ (fun y : ℂ => c i * y ^ i) 0)) n]
  exact Finset.sum_eq_zero (fun i hi => iterate_dslope_monomial_zero (c i) n i (Finset.mem_range.mp hi))

theorem tailOperator_eq_zero_of_polynomial [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) (f : Hol V R r) (n : ℕ) (c : V → ℕ → ℂ)
    (he : ∀ z ∈ cylinder V R r, f.function z = ∑ i ∈ Finset.range n, c z.1 i * z.2 ^ i) :
    tailOperator (V := V) hr n f = 0 := by
  apply BoundedHolomorphic.ext
  intro z hz
  rw [function_zero hz, tailOperator_apply (V := V) hr n f hz]
  have hc := iterate_ySlope_congr hr (fun w hw => he w hw) n hz
  rw [hc]
  change (fun y => (ySlope^[n] (fun w : V × ℂ =>
    ∑ i ∈ Finset.range n, c w.1 i * w.2 ^ i)) (z.1, y)) z.2 = 0
  rw [iterate_ySlope_slice]
  change (Function.swap dslope (0 : ℂ))^[n]
    (fun y => ∑ i ∈ Finset.range n, c z.1 i * y ^ i) z.2 = 0
  rw [iterate_dslope_polynomial_zero]
  rfl

theorem tail_center_zero [FiniteDimensional ℂ V]
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (f : Hol V R r)
    (hz : ∀ y ∈ ball (0 : ℂ) r, f.function (0, y) = 0) (n : ℕ)
    {y : ℂ} (hy : y ∈ ball 0 r) : (ySlope^[n] f.function) (0, y) = 0 := by
  have hh := norm_iterate_dslope_le hr (hol_slice_analytic f (mem_ball_self hR))
    (M := 0) (fun y hy => by rw [hz y hy, norm_zero]) n y hy
  rw [← iterate_ySlope_slice n f.function 0] at hh
  exact norm_le_zero_iff.mp (by simpa only [mul_zero] using hh)

def tailCoefficient {R r : ℝ} (f : Hol V R r) (i : ℕ) (x : V) : ℂ :=
  (ySlope^[i] f.function) (x, 0)

theorem tailCoefficient_analytic [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) (f : Hol V R r) (i : ℕ) :
    AnalyticOnNhd ℂ (tailCoefficient f i) (ball 0 R) :=
  (analyticOnNhd_iterate_ySlope (V := V) hr f.analytic i).comp
    (analyticOnNhd_id.prod analyticOnNhd_const) (fun _ hx => ⟨hx, mem_ball_self hr⟩)

theorem remainder_polynomial [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) (n : ℕ) (f : Hol V R r)
    (hf : tailOperator (V := V) hr n f = 0) {z : V × ℂ} (hz : z ∈ cylinder V R r) :
    f.function z = ∑ i ∈ Finset.range n, tailCoefficient f i z.1 * z.2 ^ i := by
  have he := finite_taylor_identity f.function n z
  have ht := tailOperator_apply (V := V) hr n f hz
  rw [hf, function_zero hz] at ht
  simpa only [← ht, mul_zero, add_zero, tailCoefficient] using he

theorem exists_normalized_division [FiniteDimensional ℂ V]
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (n : ℕ) (F : Hol V R r)
    (hc : ∀ y ∈ ball (0 : ℂ) r, F.function (0, y) = y ^ n)
    (hs : (2 / r) ^ n * ‖yCoordinate hr ^ n - F‖ < 1) :
    ∃ q : Hol V R r, ∃ c : V → ℕ → ℂ,
      (∀ y ∈ ball (0 : ℂ) r, q.function (0, y) = 1) ∧
      (∀ i, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R)) ∧
      (∀ i, c 0 i = 0) ∧
      ∀ z ∈ cylinder V R r,
        F.function z * q.function z = z.2 ^ n + ∑ i ∈ Finset.range n, c z.1 i * z.2 ^ i := by
  let _ := boundedHolomorphicComplete (V := V) (polydisc V R r)
  let Q := tailOperator (V := V) (R := R) hr n
  let m : Hol V R r := yCoordinate hr ^ n
  let e : Hol V R r := m - F
  have hs' : ‖Q‖ * ‖e‖ < 1 :=
    (mul_le_mul_of_nonneg_right (norm_tailOperator_le (V := V) hr n) (norm_nonneg _)).trans_lt hs
  have hm : ∀ f : Hol V R r, Q (m * f) = f := tailOperator_mul_pow (V := V) hr n
  have hm1 : Q m = 1 := by simpa only [mul_one] using hm 1
  obtain ⟨q, hq, _⟩ := exists_unique_affine_fixedPoint Q e (1 : Hol V R r) hs'
  have hec : ∀ y ∈ ball (0 : ℂ) r, e.function (0, y) = 0 := by
    intro y hy
    have hz : (0, y) ∈ cylinder V R r := ⟨mem_ball_self hR, hy⟩
    simp only [e, m, function_sub (U := polydisc V R r) _ _ hz,
      function_pow (U := polydisc V R r) _ _ hz, yCoordinate_apply hr hz, hc y hy, sub_self]
  have hqc : ∀ y ∈ ball (0 : ℂ) r, q.function (0, y) = 1 := by
    intro y hy
    have hz : (0, y) ∈ cylinder V R r := ⟨mem_ball_self hR, hy⟩
    have hzero := tail_center_zero (V := V) hR hr (e * q) (fun t ht => by
      rw [function_mul _ _ (show (0, t) ∈ polydisc V R r from ⟨mem_ball_self hR, ht⟩),
        hec t ht, zero_mul]) n hy
    have hh := congrArg (fun f : Hol V R r => f.function (0, y)) hq
    rw [function_add _ _ hz, function_one hz, tailOperator_apply (V := V) hr n _ hz, hzero, add_zero] at hh
    exact hh
  let a : Hol V R r := m - F * q
  have hQa : Q a = 0 := by
    have hF : F = m - e := by dsimp [e]; abel
    change Q (m - F * q) = 0
    rw [hF, sub_mul, map_sub, map_sub, hm1, hm]
    calc
      1 - (q - Q (e * q)) = 1 + Q (e * q) - q := by abel
      _ = 0 := sub_eq_zero.mpr hq.symm
  have hac : ∀ y ∈ ball (0 : ℂ) r, a.function (0, y) = 0 := by
    intro y hy
    have hz : (0, y) ∈ cylinder V R r := ⟨mem_ball_self hR, hy⟩
    simp only [a, m, function_sub (U := polydisc V R r) _ _ hz,
      function_mul (U := polydisc V R r) _ _ hz,
      function_pow (U := polydisc V R r) _ _ hz, yCoordinate_apply hr hz,
      hc y hy, hqc y hy, mul_one, sub_self]
  refine ⟨q, fun x i => -tailCoefficient a i x, hqc,
    fun i => (tailCoefficient_analytic (V := V) hr a i).neg, ?_, ?_⟩
  · intro i
    change -tailCoefficient a i 0 = 0
    rw [show tailCoefficient a i 0 = 0 from tail_center_zero (V := V) hR hr a hac i (mem_ball_self hr), neg_zero]
  · intro z hz
    have ha := remainder_polynomial (V := V) hr n a hQa hz
    have he : a.function z = z.2 ^ n - F.function z * q.function z := by
      simp only [a, m, function_sub (U := polydisc V R r) _ _ hz,
        function_mul (U := polydisc V R r) _ _ hz,
        function_pow (U := polydisc V R r) _ _ hz, yCoordinate_apply hr hz]
    rw [he] at ha
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination -ha

end Oka.Preparation
