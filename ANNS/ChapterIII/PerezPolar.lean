module

public import ANNS.ChapterIII.PerezPolarBase
public import ANNS.ChapterIII.PerezPolarIntegral

/-! # ANNS III.3.22. From angular bounds to the annular area estimate -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Real

namespace ANNS.ChapterIII.Dynamics.Perez

/-- Integrating the finite angular lower bounds over a closed annulus.
The exponent `2 * n + 4` comes from the derivative of the Laurent mode
of index `-(n + 1)`. The coefficients need no sign or summability hypothesis. -/
theorem polar_lower_bound (g : ℂ → ℝ) (a : ℕ → ℝ) (N : ℕ) {ρ R : ℝ}
    (hρ : 1 < ρ) (hR : ρ < R)
    (hg : ContinuousOn g {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R})
    (hc : ∀ r ∈ Icc ρ R,
      (2 * π) * (1 + ∑ n ∈ Finset.range N, a n / r ^ (2 * n + 4)) ≤
        ∫ θ in Ioo (-π) π, g ((r : ℂ) * (Circle.exp θ : ℂ))) :
    π * (R^2 - ρ^2 + ∑ n ∈ Finset.range N, a n / (↑n + 1) *
      (1 / ρ ^ (2 * n + 2) - 1 / R ^ (2 * n + 2))) ≤
        ∫ z in {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R}, g z := by
  have hpos := zero_lt_one.trans hρ
  rw [← Polar.integrate_bound a N hpos hR.le]
  exact Polar.integrate_circles g (Polar.bound a N) hpos hR.le hg
    (Polar.bound_continuous a N hpos) hc

end ANNS.ChapterIII.Dynamics.Perez
