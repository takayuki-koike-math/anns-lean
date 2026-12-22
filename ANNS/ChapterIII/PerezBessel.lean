module

public import ANNS.ChapterIII.PerezBesselModes
public import Mathlib.Analysis.Complex.TaylorSeries

/-! # ANNS III.3.22. Angular energy of a normalized exterior map

For a holomorphic function B on the disk, differentiate z + B(1/z) - B(0)
and apply Bessel's inequality to the Taylor series of the derivative of B.
The argument takes place on each fixed circle of radius greater than one.
No boundary regularity or univalence assumption is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped Real

namespace ANNS.ChapterIII.Dynamics.Perez.Bessel

variable {B : ℂ → ℂ}

private theorem exterior_deriv (hB : DifferentiableOn ℂ B (ball 0 1))
    {z : ℂ} (hz : z ≠ 0) (ht : z⁻¹ ∈ ball (0 : ℂ) 1) :
    deriv (fun z : ℂ => z + (B z⁻¹ - B 0)) z - 1 = -(z⁻¹ ^ 2) * deriv B z⁻¹ := by
  have hi : HasDerivAt (fun t : ℂ => t⁻¹) (-1 / z ^ 2) z := (hasDerivAt_id' z).inv hz
  have hd : HasDerivAt (fun t : ℂ => B t⁻¹) (deriv B z⁻¹ * (-1 / z ^ 2)) z :=
    (hB.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt.comp z hi
  have hsum : HasDerivAt (fun z : ℂ => z + (B z⁻¹ - B 0))
      (1 + deriv B z⁻¹ * (-1 / z ^ 2)) z :=
    (hasDerivAt_id' z).add (hd.sub_const (B 0))
  rw [hsum.deriv, div_eq_mul_inv, inv_pow]
  ring

private def coeff (B : ℂ → ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  -(iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)) * (r : ℂ)⁻¹ ^ (n + 2)

private theorem series (hB : DifferentiableOn ℂ B (ball 0 1))
    {r : ℝ} (hr : 1 < r) (θ : ℝ) :
    HasSum (fun n : ℕ => coeff B r n * ((Circle.exp θ : ℂ)⁻¹) ^ (n + 2))
      (deriv (fun z : ℂ => z + (B z⁻¹ - B 0)) ((r : ℂ) * (Circle.exp θ : ℂ)) - 1) := by
  have hpos : 0 < r := by linarith
  have hz : ‖(r : ℂ) * (Circle.exp θ : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe, mul_one]
  have hn : (r : ℂ) * (Circle.exp θ : ℂ) ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hpos)
  have ht : ((r : ℂ) * (Circle.exp θ : ℂ))⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_inv, hz]
    exact inv_lt_one_of_one_lt₀ hr
  rw [exterior_deriv hB hn ht]
  refine ((Complex.hasSum_taylorSeries_on_ball (hB.deriv isOpen_ball) ht).mul_left
    (-(((r : ℂ) * (Circle.exp θ : ℂ))⁻¹ ^ 2))).congr_fun ?_
  intro n
  simp only [coeff, sub_zero, smul_eq_mul, mul_inv_rev, mul_pow, pow_add, div_eq_mul_inv]
  ring

/-- The energy on a circle of radius r bounds the squared Taylor coefficients
of B′ after the change of variable t = 1/z. -/
theorem circle_lower (hB : DifferentiableOn ℂ B (ball 0 1)) {r : ℝ} (hr : 1 < r) (N : ℕ) :
    (2 * π) * (1 + ∑ n ∈ Finset.range N,
      ‖iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)‖ ^ 2 / r ^ (2 * n + 4)) ≤
    ∫ θ in Ioo (-π) π, ‖deriv (fun z : ℂ => z + (B z⁻¹ - B 0))
      ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 := by
  have eq (n : ℕ) : ‖coeff B r n‖ ^ 2 =
      ‖iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)‖ ^ 2 / r ^ (2 * n + 4) := by
    rw [coeff, norm_mul, norm_neg, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < r), mul_pow, ← pow_mul, inv_pow, ← div_eq_mul_inv,
      show (n + 2) * 2 = 2 * n + 4 by omega]
  simpa only [eq] using lower (f := fun θ => deriv (fun z : ℂ => z + (B z⁻¹ - B 0))
    ((r : ℂ) * (Circle.exp θ : ℂ))) N (series hB hr)

end ANNS.ChapterIII.Dynamics.Perez.Bessel
