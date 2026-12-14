module

public import ANNS.ChapterI.RegularizedMax
public import ANNS.ChapterI.HessianConvexity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # ANNS Mini-Exercise I.4.11

As in Appendix pp. 807–809, a locally finite family allows arbitrarily large
values at the positive integers. We use the smooth convex ramp supplied by
I.4.9, instead of twice integrating translated bumps. Adding exp makes both
derivatives strictly positive. The resulting functions are smooth on all of R.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace ANNS.ConvexMajorants

noncomputable def rampKernel : RegularizedMax.Kernel (1 / 4) :=
  RegularizedMax.standardProfile.toKernel (by norm_num)

noncomputable def ramp (x : ℝ) : ℝ := rampKernel.regularized (0, x)

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  rampKernel.contDiff_regularized.comp (contDiff_const.prodMk contDiff_id)

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x :=
  (le_max_left 0 x).trans (rampKernel.max_le_regularized (0, x))

theorem monotone_ramp : Monotone ramp :=
  fun _ _ h => rampKernel.monotone_regularized ⟨le_rfl, h⟩

theorem convexOn_ramp : ConvexOn ℝ univ ramp := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hh := rampKernel.convexOn_regularized.2
    (show (0, x) ∈ (univ : Set (ℝ × ℝ)) from mem_univ _) (mem_univ (0, y)) ha hb hab
  simpa [ramp] using hh

theorem ramp_eq_zero {x : ℝ} (hx : x ≤ -1) : ramp x = 0 := by
  exact rampKernel.regularized_eq_fst (by norm_num; linarith)

@[simp] theorem ramp_one : ramp 1 = 1 :=
  rampKernel.regularized_eq_snd (by norm_num)

noncomputable def correction (b : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, b n * ramp (x - n)

theorem term_zero_of_ge {b : ℕ → ℝ} {N n : ℕ} {x : ℝ} (hx : x + 1 < N) (hn : N ≤ n) :
    b n * ramp (x - n) = 0 := by
  have hle : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [ramp_eq_zero (by linarith), mul_zero]

theorem correction_eq_sum (b : ℕ → ℝ) {N : ℕ} {x : ℝ} (hx : x + 1 < N) :
    correction b x = ∑ n ∈ Finset.range N, b n * ramp (x - n) := by
  apply tsum_eq_sum
  intro n hn
  exact term_zero_of_ge hx (by simpa only [Finset.mem_range, not_lt] using hn)

theorem summable_correction (b : ℕ → ℝ) (x : ℝ) :
    Summable (fun n : ℕ => b n * ramp (x - n)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
  exact (hasSum_sum_of_ne_finset_zero (s := Finset.range N)
    (fun n hn => term_zero_of_ge hN (by simpa only [Finset.mem_range, not_lt] using hn))).summable

theorem contDiff_correction (b : ℕ → ℝ) : ContDiff ℝ ∞ (correction b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 1)
  have hs : ContDiff ℝ ∞ (fun y : ℝ => ∑ n ∈ Finset.range N, b n * ramp (y - n)) :=
    ContDiff.sum (fun n _ => contDiff_const.mul (contDiff_ramp.comp (contDiff_id.sub contDiff_const)))
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (show x < (N : ℝ) - 1 by linarith)] with y hy
  change y < (N : ℝ) - 1 at hy
  exact correction_eq_sum b (by linarith)

theorem monotone_correction {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) : Monotone (correction b) := by
  intro x y hxy
  exact Summable.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (monotone_ramp (sub_le_sub_right hxy _)) (hb n))
    (summable_correction b x) (summable_correction b y)

theorem convexOn_correction {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    ConvexOn ℝ univ (correction b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a d ha hd had
  have hm (n : ℕ) : b n * ramp (a * x + d * y - n) ≤
      a * (b n * ramp (x - n)) + d * (b n * ramp (y - n)) := by
    have hh := convexOn_ramp.2 (mem_univ (x - n)) (mem_univ (y - n)) ha hd had
    have he : a * (x - n) + d * (y - n) = a * x + d * y - n := by
      nlinarith [congrArg (fun c : ℝ => c * n) had]
    simp only [smul_eq_mul, he] at hh
    convert mul_le_mul_of_nonneg_left hh (hb n) using 1
    ring
  have hs := ((summable_correction b x).mul_left a).add ((summable_correction b y).mul_left d)
  have hh := Summable.tsum_le_tsum hm (summable_correction b (a * x + d * y)) hs
  simpa only [Summable.tsum_add ((summable_correction b x).mul_left a)
      ((summable_correction b y).mul_left d), tsum_mul_left, smul_eq_mul, correction] using hh

theorem deriv2_correction_nonneg {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (x : ℝ) :
    0 ≤ deriv (deriv (correction b)) x := by
  have hf : ContDiff ℝ 2 (correction b) := (contDiff_correction b).of_le (by norm_num)
  have hh := Convexity.hessian_nonneg_of_convexOn isOpen_univ hf.contDiffOn
    (convexOn_correction hb) (mem_univ x) (1 : ℝ)
  simpa [Convexity.hessian_real_apply hf.contDiffAt] using hh

noncomputable def coefficients (y : ℕ → ℝ) (n : ℕ) : ℝ := max 0 (y (n + 1)) + 1

theorem coefficients_pos (y : ℕ → ℝ) (n : ℕ) : 0 < coefficients y n := by
  have := le_max_left 0 (y (n + 1))
  unfold coefficients
  linarith

noncomputable def majorant (y : ℕ → ℝ) (x : ℝ) : ℝ := Real.exp x + correction (coefficients y) x

theorem contDiff_majorant (y : ℕ → ℝ) : ContDiff ℝ ∞ (majorant y) :=
  Real.contDiff_exp.add (contDiff_correction _)

theorem deriv_majorant (y : ℕ → ℝ) (x : ℝ) :
    deriv (majorant y) x = Real.exp x + deriv (correction (coefficients y)) x := by
  exact ((Real.hasDerivAt_exp x).fun_add
    ((contDiff_correction _).differentiable (by norm_num) x).hasDerivAt).deriv

theorem deriv2_majorant (y : ℕ → ℝ) (x : ℝ) :
    deriv (deriv (majorant y)) x = Real.exp x + deriv (deriv (correction (coefficients y))) x := by
  rw [show deriv (majorant y) = (fun x => Real.exp x + deriv (correction (coefficients y)) x) from
    funext (deriv_majorant y)]
  have hg : ContDiff ℝ (1 + 1) (correction (coefficients y)) :=
    (contDiff_correction _).of_le (by norm_num)
  exact ((Real.hasDerivAt_exp x).fun_add
    (hg.deriv'.differentiable one_ne_zero x).hasDerivAt).deriv

theorem deriv_majorant_pos (y : ℕ → ℝ) (x : ℝ) : 0 < deriv (majorant y) x := by
  rw [deriv_majorant]
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (monotone_correction (fun n => (coefficients_pos y n).le)).deriv_nonneg

theorem deriv2_majorant_pos (y : ℕ → ℝ) (x : ℝ) : 0 < deriv (deriv (majorant y)) x := by
  rw [deriv2_majorant]
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (deriv2_correction_nonneg (fun n => (coefficients_pos y n).le) x)

theorem majorant_gt_succ (y : ℕ → ℝ) (n : ℕ) : y (n + 1) < majorant y (n + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) + 2)
  have hnN : n < N := by exact_mod_cast (show (n : ℝ) < N by linarith)
  have hterm : coefficients y n ≤ correction (coefficients y) (n + 1) := by
    rw [correction_eq_sum _ (N := N) (by linarith)]
    have hh := Finset.single_le_sum
      (f := fun k : ℕ => coefficients y k * ramp ((n : ℝ) + 1 - k))
      (fun k _ => mul_nonneg (coefficients_pos y k).le (ramp_nonneg _))
      (Finset.mem_range.mpr hnN)
    simpa using hh
  have hy := le_max_right 0 (y (n + 1))
  have hcoeff : y (n + 1) < coefficients y n := by
    unfold coefficients
    linarith
  exact hcoeff.trans_le hterm |>.trans (lt_add_of_pos_left _ (Real.exp_pos _))

end ANNS.ConvexMajorants

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.4.11(i), with a globally smooth majorant and globally positive derivatives. -/
theorem mini_exercise_4_11_i (y : ℕ → ℝ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ n : ℕ, 0 < n → y n < θ n) ∧
      (∀ x : ℝ, 0 < deriv θ x) ∧ (∀ x : ℝ, 0 < deriv (deriv θ) x) := by
  refine ⟨ConvexMajorants.majorant y, ConvexMajorants.contDiff_majorant y, ?_,
    ConvexMajorants.deriv_majorant_pos y, ConvexMajorants.deriv2_majorant_pos y⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => simpa only [Nat.cast_add, Nat.cast_one] using ConvexMajorants.majorant_gt_succ y n

/-- ANNS Mini-Exercise I.4.11(ii). Only continuity on the nonnegative half-line is required. -/
theorem mini_exercise_4_11_ii {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x : ℝ, 0 < x → f x < χ x) ∧
      (∀ x : ℝ, 0 < deriv χ x) ∧ (∀ x : ℝ, 0 < deriv (deriv χ) x) := by
  have hb (n : ℕ) : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) n, f x ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hf.mono (fun _ hx => hx.1))
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  choose y hy using hb
  obtain ⟨θ, hθ, hbound, hd, hdd⟩ := mini_exercise_4_11_i y
  let χ : ℝ → ℝ := fun x => θ (x + 1)
  have hχ : ContDiff ℝ ∞ χ := hθ.comp (contDiff_id.add contDiff_const)
  have hχd (x : ℝ) : deriv χ x = deriv θ (x + 1) := by
    have hh := ((hθ.differentiable (by norm_num) (x + 1)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const 1)).deriv
    change deriv χ x = deriv θ (x + 1) * 1 at hh
    simpa only [mul_one] using hh
  have hχdd (x : ℝ) : deriv (deriv χ) x = deriv (deriv θ) (x + 1) := by
    rw [show deriv χ = (fun x => deriv θ (x + 1)) from funext hχd]
    have hθ₂ : ContDiff ℝ (1 + 1) θ := hθ.of_le (by norm_num)
    have hh := ((hθ₂.deriv'.differentiable one_ne_zero (x + 1)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const 1)).deriv
    change deriv (fun x => deriv θ (x + 1)) x = deriv (deriv θ) (x + 1) * 1 at hh
    simpa only [mul_one] using hh
  refine ⟨χ, hχ, ?_, fun x => hχd x ▸ hd (x + 1), fun x => hχdd x ▸ hdd (x + 1)⟩
  intro x hx
  have hn : 0 < Nat.ceil x := Nat.ceil_pos.mpr hx
  have hle := hy (Nat.ceil x) x ⟨hx.le, Nat.le_ceil x⟩
  have hm := (strictMono_of_deriv_pos hd).monotone (Nat.ceil_lt_add_one hx.le).le
  exact hle.trans_lt ((hbound _ hn).trans_le hm)

end ANNS.ChapterI
