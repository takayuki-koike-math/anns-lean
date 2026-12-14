module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic

/-! # ANNS Example I.4.9: regularized maximum

The two-dimensional smoothing kernel is derived from the one-dimensional
profile in ANNS. The integral, its smoothness, order properties, translation
identity, and exact agreement with max outside the transition strip are proved.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ContDiff Convolution

namespace ANNS.RegularizedMax

local instance : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

local instance : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
  rw [Measure.volume_eq_prod]
  constructor
  change Measure.map (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x))
    (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,
    Measure.map_neg_eq_self]

/-- A smooth probability density on the square, with zero first moments. -/
structure Kernel (ε : ℝ) where
  density : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ density
  nonneg : ∀ t, 0 ≤ density t
  support_bound : ∀ t, density t ≠ 0 → |t.1| ≤ ε ∧ |t.2| ≤ ε
  mass : (∫ t, density t) = 1
  moment_fst : (∫ t, t.1 * density t) = 0
  moment_snd : (∫ t, t.2 * density t) = 0

namespace Kernel

variable {ε : ℝ} (K : Kernel ε)

theorem hasCompactSupport : HasCompactSupport K.density := by
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨Icc (-ε) ε ×ˢ Icc (-ε) ε, isCompact_Icc.prod isCompact_Icc, ?_⟩
  intro t ht
  by_contra hn
  have hh := K.support_bound t hn
  exact ht ⟨abs_le.mp hh.1, abs_le.mp hh.2⟩

theorem integrable_mul {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t => f t * K.density t) :=
  (hf.mul K.smooth.continuous).integrable_of_hasCompactSupport K.hasCompactSupport.mul_left

theorem integrable : Integrable K.density :=
  K.smooth.continuous.integrable_of_hasCompactSupport K.hasCompactSupport

noncomputable def regularized (s : ℝ × ℝ) : ℝ :=
  ∫ t : ℝ × ℝ, max (s.1 + t.1) (s.2 + t.2) * K.density t

theorem integrable_regularized (s : ℝ × ℝ) :
    Integrable (fun t : ℝ × ℝ => max (s.1 + t.1) (s.2 + t.2) * K.density t) :=
  K.integrable_mul (by fun_prop)

theorem regularized_eq_convolution :
    K.regularized = (fun t => K.density (-t)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun s : ℝ × ℝ => max s.1 s.2) := by
  funext s
  rw [regularized, convolution_def]
  rw [← integral_neg_eq_self (fun t : ℝ × ℝ =>
    (ContinuousLinearMap.lsmul ℝ ℝ) (K.density (-t)) (max (s - t).1 (s - t).2)) volume]
  apply integral_congr_ae
  filter_upwards [] with t
  simp [sub_eq_add_neg, mul_comm]

theorem contDiff_regularized : ContDiff ℝ ∞ K.regularized := by
  rw [K.regularized_eq_convolution]
  have hc : HasCompactSupport (fun t => K.density (-t)) := by
    simpa [Function.comp_def] using K.hasCompactSupport.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))
  exact hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (K.smooth.comp contDiff_neg) ((continuous_fst.max continuous_snd).locallyIntegrable)

theorem monotone_regularized {s t : ℝ × ℝ} (hst : s ≤ t) :
    K.regularized s ≤ K.regularized t := by
  apply integral_mono (K.integrable_regularized s) (K.integrable_regularized t)
  intro u
  exact mul_le_mul_of_nonneg_right
    (max_le_max (by linarith [hst.1]) (by linarith [hst.2])) (K.nonneg u)

theorem convexOn_regularized : ConvexOn ℝ univ K.regularized := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  have hi := ((K.integrable_regularized s).const_mul a).add ((K.integrable_regularized t).const_mul b)
  have hh : K.regularized (a • s + b • t) ≤
      ∫ u : ℝ × ℝ, a * (max (s.1 + u.1) (s.2 + u.2) * K.density u) +
        b * (max (t.1 + u.1) (t.2 + u.2) * K.density u) := by
    apply integral_mono (K.integrable_regularized _) hi
    intro u
    have hm : max ((a • s + b • t).1 + u.1) ((a • s + b • t).2 + u.2) ≤
        a * max (s.1 + u.1) (s.2 + u.2) + b * max (t.1 + u.1) (t.2 + u.2) := by
      apply max_le
      · have h1 := mul_le_mul_of_nonneg_left (le_max_left (s.1 + u.1) (s.2 + u.2)) ha
        have h2 := mul_le_mul_of_nonneg_left (le_max_left (t.1 + u.1) (t.2 + u.2)) hb
        change a * s.1 + b * t.1 + u.1 ≤ _
        nlinarith [add_le_add h1 h2, congrArg (fun c : ℝ => c * u.1) hab]
      · have h1 := mul_le_mul_of_nonneg_left (le_max_right (s.1 + u.1) (s.2 + u.2)) ha
        have h2 := mul_le_mul_of_nonneg_left (le_max_right (t.1 + u.1) (t.2 + u.2)) hb
        change a * s.2 + b * t.2 + u.2 ≤ _
        nlinarith [add_le_add h1 h2, congrArg (fun c : ℝ => c * u.2) hab]
    change _ ≤ a * (max (s.1 + u.1) (s.2 + u.2) * K.density u) +
      b * (max (t.1 + u.1) (t.2 + u.2) * K.density u)
    convert mul_le_mul_of_nonneg_right hm (K.nonneg u) using 1
    ring
  simpa only [integral_add ((K.integrable_regularized s).const_mul a)
    ((K.integrable_regularized t).const_mul b), integral_const_mul, smul_eq_mul, regularized] using hh

theorem regularized_add (s : ℝ × ℝ) (a : ℝ) :
    K.regularized (s + (a, a)) = K.regularized s + a := by
  have he : (fun t : ℝ × ℝ => max ((s + (a, a)).1 + t.1) ((s + (a, a)).2 + t.2) * K.density t) =
      (fun t => max (s.1 + t.1) (s.2 + t.2) * K.density t + a * K.density t) := by
    funext t
    change max (s.1 + a + t.1) (s.2 + a + t.2) * K.density t = _
    rw [show s.1 + a + t.1 = s.1 + t.1 + a by ring,
      show s.2 + a + t.2 = s.2 + t.2 + a by ring, max_add_add_right]
    ring
  unfold regularized
  rw [he, integral_add (K.integrable_regularized s) (K.integrable.const_mul a),
    integral_const_mul, K.mass, mul_one]

theorem regularized_eq_fst {s : ℝ × ℝ} (hs : 2 * ε < s.1 - s.2) :
    K.regularized s = s.1 := by
  have he : (fun t : ℝ × ℝ => max (s.1 + t.1) (s.2 + t.2) * K.density t) =
      (fun t => s.1 * K.density t + t.1 * K.density t) := by
    funext t
    by_cases ht : K.density t = 0
    · simp [ht]
    · have hb := K.support_bound t ht
      have h1 := (abs_le.mp hb.1).1
      have h2 := (abs_le.mp hb.2).2
      rw [max_eq_left (by linarith : s.2 + t.2 ≤ s.1 + t.1)]
      ring
  rw [regularized, he, integral_add (K.integrable.const_mul _) (K.integrable_mul continuous_fst),
    integral_const_mul, K.mass, K.moment_fst]
  ring

theorem regularized_eq_snd {s : ℝ × ℝ} (hs : 2 * ε < s.2 - s.1) :
    K.regularized s = s.2 := by
  have he : (fun t : ℝ × ℝ => max (s.1 + t.1) (s.2 + t.2) * K.density t) =
      (fun t => s.2 * K.density t + t.2 * K.density t) := by
    funext t
    by_cases ht : K.density t = 0
    · simp [ht]
    · have hb := K.support_bound t ht
      have h1 := (abs_le.mp hb.1).2
      have h2 := (abs_le.mp hb.2).1
      rw [max_eq_right (by linarith : s.1 + t.1 ≤ s.2 + t.2)]
      ring
  rw [regularized, he, integral_add (K.integrable.const_mul _) (K.integrable_mul continuous_snd),
    integral_const_mul, K.mass, K.moment_snd]
  ring

theorem regularized_eq_max (hε : 0 ≤ ε) {s : ℝ × ℝ} (hs : 2 * ε < |s.1 - s.2|) :
    K.regularized s = max s.1 s.2 := by
  rcases lt_abs.mp hs with h | h
  · rw [K.regularized_eq_fst h, max_eq_left (by linarith)]
  · rw [K.regularized_eq_snd (by linarith), max_eq_right (by linarith)]

/-- Averaging a maximum with zero first moments never decreases it. -/
theorem max_le_regularized (s : ℝ × ℝ) : max s.1 s.2 ≤ K.regularized s := by
  apply max_le
  · have hh := integral_mono (K.integrable_mul (f := fun t => s.1 + t.1) (by fun_prop))
      (K.integrable_regularized s) (fun t =>
        mul_le_mul_of_nonneg_right (le_max_left _ _) (K.nonneg t))
    simp_rw [add_mul] at hh
    simpa only [integral_add (K.integrable.const_mul _) (K.integrable_mul continuous_fst),
      integral_const_mul, K.mass, K.moment_fst, mul_one, add_zero, regularized] using hh
  · have hh := integral_mono (K.integrable_mul (f := fun t => s.2 + t.2) (by fun_prop))
      (K.integrable_regularized s) (fun t =>
        mul_le_mul_of_nonneg_right (le_max_right _ _) (K.nonneg t))
    simp_rw [add_mul] at hh
    simpa only [integral_add (K.integrable.const_mul _) (K.integrable_mul continuous_snd),
      integral_const_mul, K.mass, K.moment_snd, mul_one, add_zero, regularized] using hh

end Kernel

/-- Precisely the one-dimensional profile conditions in ANNS I.4.9. -/
structure Profile where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  nonneg : ∀ t, 0 ≤ toFun t
  support_bound : ∀ t, toFun t ≠ 0 → |t| ≤ 1
  mass : (∫ t, toFun t) = 1
  moment : (∫ t, t * toFun t) = 0

namespace Profile

variable (θ : Profile) {ε : ℝ}

noncomputable def scaled (ε t : ℝ) : ℝ := ε⁻¹ * θ.toFun (t / ε)

theorem contDiff_scaled (ε : ℝ) : ContDiff ℝ ∞ (θ.scaled ε) :=
  contDiff_const.mul (θ.smooth.comp (contDiff_id.div_const ε))

theorem integral_scaled (hε : 0 < ε) : (∫ t, θ.scaled ε t) = 1 := by
  change (∫ t : ℝ, ε⁻¹ * θ.toFun (t / ε)) = 1
  rw [integral_const_mul, Measure.integral_comp_div, θ.mass]
  simp [abs_of_pos hε, ne_of_gt hε]

theorem integral_mul_scaled (ε : ℝ) : (∫ t, t * θ.scaled ε t) = 0 := by
  have he : (fun t => t * θ.scaled ε t) = (fun t => (t / ε) * θ.toFun (t / ε)) := by
    funext t
    simp only [scaled, div_eq_mul_inv, mul_assoc]
  rw [he, Measure.integral_comp_div (fun t => t * θ.toFun t), θ.moment, smul_zero]

theorem support_scaled (hε : 0 < ε) {t : ℝ} (ht : θ.scaled ε t ≠ 0) : |t| ≤ ε := by
  have hθ : θ.toFun (t / ε) ≠ 0 := by intro hz; exact ht (by simp [scaled, hz])
  have hb := θ.support_bound (t / ε) hθ
  rw [abs_div, abs_of_pos hε, div_le_one hε] at hb
  exact hb

noncomputable def toKernel (hε : 0 < ε) : Kernel ε where
  density t := θ.scaled ε t.1 * θ.scaled ε t.2
  smooth := (θ.contDiff_scaled ε |>.comp contDiff_fst).mul
    (θ.contDiff_scaled ε |>.comp contDiff_snd)
  nonneg t := mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (θ.nonneg _))
    (mul_nonneg (inv_nonneg.mpr hε.le) (θ.nonneg _))
  support_bound t ht := ⟨θ.support_scaled hε (left_ne_zero_of_mul ht),
    θ.support_scaled hε (right_ne_zero_of_mul ht)⟩
  mass := by
    rw [Measure.volume_eq_prod, integral_prod_mul, θ.integral_scaled hε]
    norm_num
  moment_fst := by
    have he : (fun t : ℝ × ℝ => t.1 * (θ.scaled ε t.1 * θ.scaled ε t.2)) =
        (fun t => (t.1 * θ.scaled ε t.1) * θ.scaled ε t.2) := by funext t; ring
    rw [he, Measure.volume_eq_prod,
      integral_prod_mul (fun t => t * θ.scaled ε t) (θ.scaled ε), θ.integral_mul_scaled ε, zero_mul]
  moment_snd := by
    have he : (fun t : ℝ × ℝ => t.2 * (θ.scaled ε t.1 * θ.scaled ε t.2)) =
        (fun t => θ.scaled ε t.1 * (t.2 * θ.scaled ε t.2)) := by funext t; ring
    rw [he, Measure.volume_eq_prod,
      integral_prod_mul (θ.scaled ε) (fun t => t * θ.scaled ε t), θ.integral_mul_scaled ε, mul_zero]

/-- The constructed kernel gives exactly the double-integral formula printed in ANNS. -/
theorem regularized_eq_formula (hε : 0 < ε) (s : ℝ × ℝ) :
    (θ.toKernel hε).regularized s = ε⁻¹ ^ 2 *
      ∫ t : ℝ × ℝ, max (s.1 + t.1) (s.2 + t.2) * θ.toFun (t.1 / ε) * θ.toFun (t.2 / ε) := by
  rw [Kernel.regularized, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  dsimp [toKernel, scaled]
  ring

end Profile

/-- An actual profile, obtained by normalizing an even smooth bump of outer radius one. -/
noncomputable def standardProfile : Profile := by
  let f : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  refine ⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, ?_, f.integral_normed, ?_⟩
  · intro t ht
    have hm : t ∈ Function.support (f.normed volume) := ht
    rw [f.support_normed_eq] at hm
    have habs : |t| < 1 := by simpa [f, Metric.mem_ball, Real.dist_eq] using hm
    exact habs.le
  · have hh := integral_neg_eq_self (fun t : ℝ => t * f.normed volume t) volume
    simp only [f.normed_neg, neg_mul, integral_neg] at hh
    linarith

end ANNS.RegularizedMax

namespace ANNS.ChapterI

/-- ANNS Example I.4.9: all properties of the exact regularized-maximum formula. -/
theorem example_4_9 (θ : RegularizedMax.Profile) {ε : ℝ} (hε : 0 < ε) :
    let R := (θ.toKernel hε).regularized
    ContDiff ℝ ∞ R ∧ Monotone R ∧ ConvexOn ℝ univ R ∧
      (∀ s : ℝ × ℝ, 2 * ε < |s.1 - s.2| → R s = max s.1 s.2) ∧
      ∀ (s : ℝ × ℝ) (a : ℝ), R (s + (a, a)) = R s + a := by
  let K := θ.toKernel hε
  exact ⟨K.contDiff_regularized, fun _ _ h => K.monotone_regularized h,
    K.convexOn_regularized, fun _ h => K.regularized_eq_max hε.le h, K.regularized_add⟩

end ANNS.ChapterI
