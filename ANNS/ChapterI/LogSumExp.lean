module

public import ANNS.ChapterI.HessianConvexity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # ANNS Mini-Exercise I.4.10

Following Appendix pp. 805–807, compute the Hessian quadratic form and apply
weighted Cauchy–Schwarz. The additional constant 1 makes that form positive.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace ANNS.LogSumExp

variable {ι : Type*} [Fintype ι]

noncomputable def sumExp (x : ι → ℝ) : ℝ := ∑ i, Real.exp (x i)
noncomputable def first (x v : ι → ℝ) : ℝ := ∑ i, v i * Real.exp (x i)
noncomputable def second (x v : ι → ℝ) : ℝ := ∑ i, (v i) ^ 2 * Real.exp (x i)
noncomputable def logSumExp (c : ℝ) (x : ι → ℝ) : ℝ := Real.log (c + sumExp x)

theorem sumExp_pos [Nonempty ι] (x : ι → ℝ) : 0 < sumExp x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem contDiff_logSumExp [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : ContDiff ℝ ∞ (logSumExp (ι := ι) c) := by
  change ContDiff ℝ ∞ (fun x : ι → ℝ => Real.log (c + ∑ i, Real.exp (x i)))
  apply (contDiff_const.add (ContDiff.sum (fun i _ =>
    (contDiff_apply ℝ (fun _ : ι => ℝ) i).exp))).log
  intro x
  exact ne_of_gt (add_pos_of_nonneg_of_pos hc (sumExp_pos x))

theorem hasDerivAt_sum_line (c : ℝ) (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c + sumExp (x + t • v)) (first (x + t • v) v) t := by
  have h (i : ι) : HasDerivAt (fun t : ℝ => Real.exp (x i + t * v i))
      (Real.exp (x i + t * v i) * v i) t := by
    have hd := (((hasDerivAt_const t (x i)).add ((hasDerivAt_id t).mul_const (v i))).exp)
    change HasDerivAt (fun t : ℝ => Real.exp (x i + t * v i))
      (Real.exp (x i + t * v i) * (0 + 1 * v i)) t at hd
    simpa only [zero_add, one_mul] using hd
  have hh := (hasDerivAt_const t c).add (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i))
  change HasDerivAt (fun t : ℝ => c + ∑ i, Real.exp (x i + t * v i))
    (0 + ∑ i, Real.exp (x i + t * v i) * v i) t at hh
  simpa only [sumExp, first, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add, mul_comm] using hh

theorem hasDerivAt_first_line (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => first (x + t • v) v) (second (x + t • v) v) t := by
  have h (i : ι) : HasDerivAt (fun t : ℝ => v i * Real.exp (x i + t * v i))
      ((v i) ^ 2 * Real.exp (x i + t * v i)) t := by
    have hh := ((((hasDerivAt_const t (x i)).add ((hasDerivAt_id t).mul_const (v i))).exp).const_mul (v i))
    convert hh using 1 <;> simp only [Pi.add_apply, id_eq]
    ring
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  exact hh

theorem deriv_logSumExp_line [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (x v : ι → ℝ) (t : ℝ) :
    deriv (fun t : ℝ => logSumExp c (x + t • v)) t =
      first (x + t • v) v / (c + sumExp (x + t • v)) := by
  exact ((hasDerivAt_sum_line c x v t).log
    (ne_of_gt (add_pos_of_nonneg_of_pos hc (sumExp_pos _)))).deriv

theorem hessian_apply [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (x v : ι → ℝ) :
    Convexity.hessian (logSumExp c) x v v =
      (second x v * (c + sumExp x) - (first x v) ^ 2) / (c + sumExp x) ^ 2 := by
  rw [Convexity.hessian_eq_deriv2_line ((contDiff_logSumExp hc).of_le (by norm_num))]
  rw [show deriv (fun t : ℝ => logSumExp c (x + t • v)) =
    (fun t => first (x + t • v) v / (c + sumExp (x + t • v))) from
      funext (deriv_logSumExp_line hc x v)]
  have hd := ((hasDerivAt_first_line x v 0).div (hasDerivAt_sum_line c x v 0)
    (by simpa using ne_of_gt (add_pos_of_nonneg_of_pos hc (sumExp_pos x)))).deriv
  change deriv (fun t : ℝ => first (x + t • v) v / (c + sumExp (x + t • v))) 0 = _ at hd
  simpa [pow_two] using hd

theorem weighted_cauchy (x v : ι → ℝ) : (first x v) ^ 2 ≤ sumExp x * second x v := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun i => Real.exp (x i)) (g := fun i => (v i) ^ 2 * Real.exp (x i))
  · exact fun _ _ => (Real.exp_pos _).le
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  · intro i _
    apply le_of_eq
    ring

theorem second_nonneg (x v : ι → ℝ) : 0 ≤ second x v :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

theorem second_pos (x : ι → ℝ) {v : ι → ℝ} (hv : v ≠ 0) : 0 < second x v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hv (funext hn)
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ i, mul_pos (sq_pos_of_ne_zero hi) (Real.exp_pos _)⟩

theorem convex_logSumExp [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ univ (logSumExp (ι := ι) c) := by
  apply Convexity.convexOn_of_hessian_nonneg convex_univ isOpen_univ
    ((contDiff_logSumExp hc).of_le (by norm_num)).contDiffOn
  intro x _ v
  rw [hessian_apply hc]
  apply div_nonneg _ (sq_nonneg _)
  have hh := weighted_cauchy x v
  have hp := mul_nonneg hc (second_nonneg x v)
  nlinarith

theorem strictlyConvexAt_logSumExp [Nonempty ι] {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    Convexity.StrictlyConvexAt (logSumExp c) x := by
  apply Convexity.strictlyConvexAt_of_positive_hessian
    ((contDiff_logSumExp hc.le).of_le (by norm_num)).contDiffAt
  intro v hv
  rw [hessian_apply hc.le]
  apply div_pos _ (sq_pos_of_pos (add_pos hc (sumExp_pos x)))
  have hh := weighted_cauchy x v
  have hp := mul_pos hc (second_pos x hv)
  nlinarith

end ANNS.LogSumExp

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.4.10(i), for any nonempty finite coordinate set. -/
theorem mini_exercise_4_10_i {ι : Type*} [Fintype ι] [Nonempty ι] :
    ConvexOn ℝ univ (fun x : ι → ℝ => Real.log (∑ i, Real.exp (x i))) := by
  have he : LogSumExp.logSumExp (ι := ι) 0 =
      (fun x : ι → ℝ => Real.log (∑ i, Real.exp (x i))) := by
    funext x
    simp [LogSumExp.logSumExp, LogSumExp.sumExp]
  rw [← he]
  exact LogSumExp.convex_logSumExp le_rfl

/-- ANNS Mini-Exercise I.4.10(ii), in the source's local strict-convexity sense. -/
theorem mini_exercise_4_10_ii {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    Convexity.StrictlyConvexAt (fun y : ι → ℝ => Real.log (1 + ∑ i, Real.exp (y i))) x :=
  LogSumExp.strictlyConvexAt_logSumExp (by norm_num) x

end ANNS.ChapterI
