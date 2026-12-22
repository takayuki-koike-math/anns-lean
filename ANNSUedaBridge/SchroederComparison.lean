module

public import ANNSUedaBridge.SchroederInitial

/-! # ANNS III.3.10. The exact majorant (254), coefficient domination and absolute convergence -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


variable {e : ℕ → ℝ} {α R M : ℝ}

theorem Recursion.dominated (hr : Recursion a μ b) (h : Divisors μ e α)
    (hR : 0 < R) (hM : 0 < M) (u : ∀ j : ℕ, 2 ≤ j → ‖a j‖ ≤ R * M^(j-2))
    (n : ℕ) : ‖b n‖ ≤ majorantSolutionSequence e R M n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · apply le_of_mul_le_mul_left _ (h.positive (n-1) (by omega))
      rw [majorantSolutionSequence_eq e R M h.positive n hn]
      refine (hr.magnitude u h.denominator n hn).trans ?_
      unfold weightedCoefficientSum
      refine Finset.sum_le_sum fun xs hx => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact spine_vertex_mono _ _ xs (fun _ _ => norm_nonneg _)
        (fun j hj => ih j (coefficient_part_lt n xs hx j hj).2)
    interval_cases n
    · rw [hr.zero,norm_zero,majorantSolutionSequence_zero]
    rw [hr.one,norm_one,majorantSolutionSequence_one]

/-- Equation (254), the estimate at every index, and absolute convergence
by Theorem II.1.1 itself, all with the same majorant. -/
theorem equation_254 (hr : Recursion a μ b) (h : Divisors μ e α)
    (hR : 0 < R) (hM : 0 < M) (u : ∀ j : ℕ, 2 ≤ j → ‖a j‖ ≤ R * M^(j-2)) :
    ∃ A : PowerSeries ℂ, PowerSeries.coeff 0 A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
      complexFormalMajorantLHS (fun j => (e j : ℂ)) A =
        PowerSeries.C (R : ℂ) * (A ^ 2 * (1 - PowerSeries.C (M : ℂ) * A)⁻¹) ∧
      (∀ n, ‖b n‖ ≤ (PowerSeries.coeff n A).re) ∧
      Converges (fun n => PowerSeries.coeff n A) := by
  obtain ⟨v,w,y⟩ := complexMajorantSolution_spec e R M h.positive
  refine ⟨_,v,w,y,?_,theorem_II_1_1 e α R M h.positive h.lower h.sub
    h.exponent_pos hR hM _ v w y⟩
  intro n
  rw [complexMajorantSolution_coeff,Complex.ofReal_re]
  exact hr.dominated h hR hM u n

end Schroeder

end
end ANNS.ChapterIII.Dynamics
