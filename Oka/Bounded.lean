module

public import Oka.Family

@[expose] public section
/-! Schwarz estimates and completeness of the algebra of bounded holomorphic functions. -/

noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka.Preparation
set_option backward.isDefEq.respectTransparency false

open TopologicalSpace BoundedContinuousFunction Classical
open scoped NNReal
theorem norm_dslope_le_of_bound {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖dslope f 0 z‖ ≤ (2 / R) * M := by
  have h0 := hb 0 (mem_ball_self hR)
  have hm : MapsTo f (ball 0 R) (closedBall (f 0) (2 * M)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb w hw])
  have h := Complex.norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn hm hz
  convert h using 1
  ring

theorem analyticOnNhd_iterate_dslope {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (n : ℕ) :
    AnalyticOnNhd ℂ ((Function.swap dslope (0 : ℂ))^[n] f) (ball 0 R) := by
  induction n with
  | zero => exact hf
  | succ n ih => simpa only [Function.iterate_succ_apply', Function.swap] using ih.dslope 0

theorem norm_iterate_dslope_le {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) :
    ∀ z ∈ ball (0 : ℂ) R,
      ‖(Function.swap dslope (0 : ℂ))^[n] f z‖ ≤ (2 / R) ^ n * M := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    have ha := analyticOnNhd_iterate_dslope hf n
    intro z hz
    have h := norm_dslope_le_of_bound hR ha ih hz
    simpa only [Function.iterate_succ_apply', Function.swap, pow_succ', mul_assoc] using h

section Banach
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem exists_unique_affine_fixedPoint (Q : A →L[ℂ] A) (e a : A)
    (hsmall : ‖Q‖ * ‖e‖ < 1) : ∃! q : A, q = a + Q (e * q) := by
  let T : A → A := fun q => a + Q (e * q)
  let K : ℝ≥0 := ⟨‖Q‖ * ‖e‖, mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  have ht : ContractingWith K T := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simp only [T, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, ← mul_sub]
    change ‖Q (e * (x - y))‖ ≤ (‖Q‖ * ‖e‖) * ‖x - y‖
    exact (Q.le_opNorm _).trans (by
      calc
        ‖Q‖ * ‖e * (x - y)‖ ≤ ‖Q‖ * (‖e‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ = (‖Q‖ * ‖e‖) * ‖x - y‖ := (mul_assoc _ _ _).symm)
  refine ⟨ht.fixedPoint T, ht.fixedPoint_isFixedPt.symm, ?_⟩
  intro q hq
  exact ht.fixedPoint_unique hq.symm

theorem exists_division_of_contraction (Q : A →L[ℂ] A) (m e g : A)
    (hm : ∀ q : A, Q (m * q) = q) (hsmall : ‖Q‖ * ‖e‖ < 1) :
    ∃ q r : A, g = (m - e) * q + r ∧ Q r = 0 := by
  obtain ⟨q, hq, _⟩ := exists_unique_affine_fixedPoint Q e (Q g) hsmall
  refine ⟨q, g - (m - e) * q, by noncomm_ring, ?_⟩
  rw [sub_mul, map_sub, map_sub, hm]
  calc
    Q g - (q - Q (e * q)) = Q g + Q (e * q) - q := by abel
    _ = 0 := sub_eq_zero.mpr hq.symm

end Banach

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem holomorphic_uniform_limit_fderiv_ball
    {f : ℕ → E → F} {g : E → F} {x : E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball x r))
    (hlim : TendstoUniformlyOn f g atTop (ball x r)) :
    DifferentiableOn ℂ g (ball x (r / 2)) ∧
      TendstoUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop (ball x (r / 2)) := by
  have hc : UniformCauchySeqOn (fun n => fderiv ℂ (f n)) atTop (ball x (r / 2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hlim.uniformCauchySeqOn
      (ε * r / 8) (by positivity)
    refine ⟨N, ?_⟩
    intro m hm n hn y hy
    have hsub : ball y (r / 2) ⊆ ball x r := by
      intro z hz
      have ht := dist_triangle z y x
      simp only [mem_ball] at hy hz ⊢
      linarith
    have hdy := (hf m).differentiableAt (isOpen_ball.mem_nhds (hsub (mem_ball_self (half_pos hr))))
    have hey := (hf n).differentiableAt (isOpen_ball.mem_nhds (hsub (mem_ball_self (half_pos hr))))
    have he := Complex.norm_fderiv_le_div_of_mapsTo_ball
      (((hf m).sub (hf n)).mono hsub) (R₂ := 2 * (ε * r / 8)) (by
        intro z hz
        change dist (f m z - f n z) (f m y - f n y) ≤ 2 * (ε * r / 8)
        calc
          _ ≤ ‖f m z - f n z‖ + ‖f m y - f n y‖ := dist_le_norm_add_norm _ _
          _ ≤ _ := by
            have hz' := hN m hm n hn z (hsub hz)
            have hy' := hN m hm n hn y (hsub (mem_ball_self (half_pos hr)))
            rw [dist_eq_norm] at hz' hy'
            linarith) (half_pos hr)
    rw [fderiv_sub hdy hey] at he
    rw [dist_eq_norm]
    apply he.trans_lt
    field_simp
    nlinarith
  have hex : ∀ y : E, ∃ a : E →L[ℂ] F,
      y ∈ ball x (r / 2) → Tendsto (fun n => fderiv ℂ (f n) y) atTop (𝓝 a) := by
    intro y
    by_cases hy : y ∈ ball x (r / 2)
    · obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hy)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose a ha using hex
  have hla := hc.tendstoUniformlyOn_of_tendsto ha
  have hsub : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  have hd : ∀ y ∈ ball x (r / 2), HasFDerivAt g (a y) y := by
    intro y hy
    exact hasFDerivAt_of_tendsto_locally_uniformly_on' isOpen_ball
      hla.tendstoLocallyUniformlyOn (fun n => (hf n).mono hsub)
      (fun z hz => hlim.tendsto_at (hsub hz)) hy
  refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, ?_⟩
  exact hla.congr_right (fun y hy => (hd y hy).fderiv.symm)

theorem holomorphic_locally_uniform_limit_fderiv [ProperSpace E]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hlim : TendstoLocallyUniformlyOn f g atTop U) :
    DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop U := by
  have hlocal : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ g (ball x r) ∧
      TendstoUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop (ball x r) := by
    intro x hx
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    have hclosed : closedBall x (R / 2) ⊆ U := by
      apply Subset.trans ?_ hRU
      exact closedBall_subset_ball (by linarith)
    have hlu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
      (closedBall x (R / 2)) hclosed (isCompact_closedBall _ _)
    have h := holomorphic_uniform_limit_fderiv_ball (half_pos hR)
      (fun n => (hf n).mono (ball_subset_closedBall.trans hclosed))
      (hlu.mono ball_subset_closedBall)
    exact ⟨R / 2 / 2, by positivity, h⟩
  constructor
  · intro x hx
    obtain ⟨r, hr, hd, _⟩ := hlocal x hx
    exact (hd.differentiableAt (ball_mem_nhds x hr)).differentiableWithinAt
  · intro v hv x hx
    obtain ⟨r, hr, _, hl⟩ := hlocal x hx
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), hl v hv⟩

end
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def extend {U : Opens (V × ℂ)} (f : U →ᵇ ℂ) (z : V × ℂ) : ℂ :=
  if h : z ∈ U then f ⟨z, h⟩ else 0

omit [NormedSpace ℂ V] in
@[simp] theorem extend_mem {U : Opens (V × ℂ)} (f : U →ᵇ ℂ) (z : V × ℂ) (hz : z ∈ U) :
    extend f z = f ⟨z, hz⟩ := dite_eq_left hz

def analyticAlgebra (U : Opens (V × ℂ)) : Subalgebra ℂ (U →ᵇ ℂ) where
  carrier := {f | AnalyticOnNhd ℂ (extend f) U}
  algebraMap_mem' c := by
    apply (show AnalyticOnNhd ℂ (fun _ : V × ℂ => c) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]
  add_mem' hf hg := (hf.add hg).congr U.isOpen (fun z hz => by
    change z ∈ U at hz
    simp [extend, hz])
  mul_mem' hf hg := (hf.mul hg).congr U.isOpen (fun z hz => by
    change z ∈ U at hz
    simp [extend, hz])
  zero_mem' := by
    apply (show AnalyticOnNhd ℂ (fun _ : V × ℂ => (0 : ℂ)) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]
  one_mem' := by
    apply (show AnalyticOnNhd ℂ (fun _ : V × ℂ => (1 : ℂ)) (U : Set _) from analyticOnNhd_const).congr U.isOpen
    intro z hz
    change z ∈ U at hz
    simp [extend, hz]

abbrev BoundedHolomorphic (U : Opens (V × ℂ)) := ↥(analyticAlgebra U)

namespace BoundedHolomorphic
variable {U : Opens (V × ℂ)}

def function (f : BoundedHolomorphic U) : V × ℂ → ℂ := extend f.val

theorem analytic (f : BoundedHolomorphic U) : AnalyticOnNhd ℂ f.function U := f.property

@[simp] theorem function_apply (f : BoundedHolomorphic U) (z : U) :
    f.function z = f.val z := extend_mem _ _ z.property

theorem norm_apply_le (f : BoundedHolomorphic U) (z : U) : ‖f.function z‖ ≤ ‖f‖ :=
  (function_apply f z) ▸ f.val.norm_coe_le_norm z

theorem function_add (f g : BoundedHolomorphic U) {z : V × ℂ} (hz : z ∈ U) :
    (f + g).function z = f.function z + g.function z := by simp [function, extend, hz]

theorem function_mul (f g : BoundedHolomorphic U) {z : V × ℂ} (hz : z ∈ U) :
    (f * g).function z = f.function z * g.function z := by simp [function, extend, hz]

theorem function_sub (f g : BoundedHolomorphic U) {z : V × ℂ} (hz : z ∈ U) :
    (f - g).function z = f.function z - g.function z := by simp [function, extend, hz]

theorem function_zero {z : V × ℂ} (hz : z ∈ U) : (0 : BoundedHolomorphic U).function z = 0 := by
  simp [function, extend, hz]

theorem function_one {z : V × ℂ} (hz : z ∈ U) : (1 : BoundedHolomorphic U).function z = 1 := by
  simp [function, extend, hz]

theorem function_pow (f : BoundedHolomorphic U) (n : ℕ) {z : V × ℂ} (hz : z ∈ U) :
    (f ^ n).function z = f.function z ^ n := by
  induction n with
  | zero => simp only [pow_zero, function_one hz]
  | succ n ih => rw [pow_succ, function_mul _ _ hz, ih, pow_succ]

theorem function_add_all (f g : BoundedHolomorphic U) :
    (f + g).function = f.function + g.function := by
  funext z
  by_cases hz : z ∈ U <;> simp [function, extend, hz]

theorem function_smul_all (c : ℂ) (f : BoundedHolomorphic U) :
    (c • f).function = c • f.function := by
  funext z
  by_cases hz : z ∈ U <;> simp [function, extend, hz]

theorem function_mul_all (f g : BoundedHolomorphic U) :
    (f * g).function = f.function * g.function := by
  funext z
  by_cases hz : z ∈ U <;> simp [function, extend, hz]

@[ext] theorem ext {f g : BoundedHolomorphic U}
    (h : ∀ z ∈ U, f.function z = g.function z) : f = g := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro z
  simpa only [function_apply] using h z z.property

def ofFun (f : V × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) : BoundedHolomorphic U :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z : U => f z)
    hf.continuousOn.domRestrict M (fun z => hb z z.property),
    hf.congr U.isOpen (fun z hz => by
      change z ∈ U at hz
      simp [extend, hz])⟩

theorem ofFun_apply (f : V × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) {z : V × ℂ} (hz : z ∈ U) :
    (ofFun f hf M hb).function z = f z := by simp [ofFun, function, extend, hz]

theorem ofFun_norm_le (f : V × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ U, ‖f z‖ ≤ M) :
    ‖ofFun f hf M hb‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).mpr (fun z => hb z z.property)

end BoundedHolomorphic

theorem analyticAlgebra_isClosed [FiniteDimensional ℂ V]
    (U : Opens (V × ℂ)) : IsClosed (analyticAlgebra U : Set (U →ᵇ ℂ)) := by
  have : ProperSpace (V × ℂ) := FiniteDimensional.proper ℂ _
  apply IsSeqClosed.isClosed
  intro f g hf hlim
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hv : TendstoUniformlyOn (fun n => extend (f n)) (extend g) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
    intro z hz
    simpa only [extend_mem _ _ hz] using hn ⟨z, hz⟩
  exact Cauchy.analyticOnNhd_of_differentiableOn U.isOpen
    (holomorphic_locally_uniform_limit_fderiv U.isOpen
      (fun n => AnalyticOnNhd.differentiableOn (hf n)) hv.tendstoLocallyUniformlyOn).1

theorem boundedHolomorphicComplete [FiniteDimensional ℂ V]
    (U : Opens (V × ℂ)) : CompleteSpace (BoundedHolomorphic U) :=
  (analyticAlgebra_isClosed U).completeSpace_coe

end Oka.Preparation
