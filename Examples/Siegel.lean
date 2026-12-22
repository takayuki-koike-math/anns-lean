import ANNS.ChapterII.Siegel

/-!
# Siegel’s majorant theorem (ANNS II.1.1)

The first theorem applies to a given normalized solution of (59).
The second also constructs one. Both provide a positive radius on
which the absolute coefficient series is summable.
-/

#check SiegelMajorant.theorem_II_1_1
#check SiegelMajorant.theorem_II_1_1_exists

open SiegelMajorant in
example (e : ℕ → ℝ) (α R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hR : 0 < R) (hM : 0 < M)
    (A : PowerSeries ℂ) (h0 : PowerSeries.coeff 0 A = 0)
    (h1 : PowerSeries.coeff 1 A = 1)
    (hA : complexFormalMajorantLHS (fun j => (e j : ℂ)) A =
      PowerSeries.C (R : ℂ) * (A ^ 2 * (1 - PowerSeries.C (M : ℂ) * A)⁻¹)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n : ℕ => ‖PowerSeries.coeff n A‖ * ρ ^ n) :=
  theorem_II_1_1 e α R M he hlower hsub hα hR hM A h0 h1 hA
