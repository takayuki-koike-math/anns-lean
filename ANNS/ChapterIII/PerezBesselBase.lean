module

public import Mathlib.Analysis.Fourier.AddCircle

/-! # ANNS III.3.22. Parseval on the interval (-π, π)

Start with an absolutely summable series on the additive circle. Pulling
its continuous sum back to the real line identifies each coefficient and
gives Parseval with the normalization used in polar coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped Real

namespace ANNS.ChapterIII.Dynamics.Perez.Bessel

local notation "τ₀" => (π - -π)
local instance period_pos : Fact (0 < τ₀) := ⟨by linarith [Real.pi_pos]⟩

theorem parseval {f : ℝ → ℂ} {c : ℤ → ℂ}
    (hs : Summable c)
    (hf : ∀ x : ℝ, HasSum (fun m : ℤ => fourier m (x : AddCircle τ₀) * c m) (f x)) :
    HasSum (fun m : ℤ => ‖c m‖ ^ 2)
      ((2 * π)⁻¹ * ∫ x in Ioo (-π) π, ‖f x‖ ^ 2) := by
  have hnorm := summable_norm_iff.mpr hs
  let F : C(AddCircle τ₀, ℂ) := ∑' m : ℤ, c m • fourier m
  have hF : HasSum (fun m : ℤ => c m • fourier (T := τ₀) m) F := by
    apply Summable.hasSum
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using hnorm
  have heval (x : AddCircle τ₀) : HasSum (fun m : ℤ => fourier m x • c m) (F x) := by
    have he : HasSum (fun m : ℤ => c m * fourier m x) (F x) :=
      (ContinuousMap.evalCLM ℂ x).hasSum hF
    exact he.congr_fun (fun _ => mul_comm _ _)
  have hcoeff : fourierCoeff F = c :=
    fourierCoeff_eq_of_hasSum_of_summable_norm heval hnorm
  have heq : f = fun x : ℝ => F (x : AddCircle τ₀) :=
    funext (fun x => (hf x).unique (heval _))
  have hp : -π < π := by linarith [Real.pi_pos]
  have heq' (m : ℤ) : fourierCoeffOn hp f m = c m := by
    rw [heq, fourierCoeffOn_eq_integral, ← congrFun hcoeff m,
      fourierCoeff_eq_intervalIntegral _ _ (-π), show -π + τ₀ = π by ring]
  have hL : MemLp f 2 (volume.restrict (Ioc (-π) π)) := by
    rw [heq]
    apply MemLp.of_bound (F.continuous.comp (AddCircle.continuous_mk' τ₀)).aestronglyMeasurable ‖F‖
    exact Filter.Eventually.of_forall (fun x => F.norm_coe_le_norm _)
  have hsum := hasSum_sq_fourierCoeffOn hp hL
  simpa only [heq', smul_eq_mul, intervalIntegral.integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo, show τ₀ = 2 * π by ring] using hsum

end ANNS.ChapterIII.Dynamics.Perez.Bessel
