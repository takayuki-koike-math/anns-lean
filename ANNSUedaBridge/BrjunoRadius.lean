module

public import ANNSUedaBridge.BrjunoScaled

/-! # ANNS III.3.12. An explicit positive radius for the normalized power series. -/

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

namespace Brjuno
open SiegelMajorant
variable {e : ℕ → ℝ} {q r : ℝ} {k n m i j N : ℕ}


variable {Q : ℕ → ℝ}


open Schroeder
variable {R M : ℝ} {a b : ℕ → ℂ} {μ : ℂ} {f : ℂ → ℂ}

/-- A radius that works even when no power bound for the divisors is available. -/
def rad (Q : ℕ → ℝ) (R M : ℝ) : ℝ := (2 * (8 * growth Q * max 1 (max R M)))⁻¹

theorem rad_pos (Q : ℕ → ℝ) (R M : ℝ) : 0 < rad Q R M := by
  have := growth_pos Q
  unfold rad
  positivity

theorem geometric (h : Returns e Q) (hb : Condition Q)
    (hr : Recursion a μ b) (w : ∀ n : ℕ, 2 ≤ n → e (n-1) ≤ ‖μ^n - μ‖)
    (hR : 0 < R) (hM : 0 < M)
    (u : ∀ j : ℕ, 2 ≤ j → ‖a j‖ ≤ R * M^(j-2)) (n : ℕ) :
    ‖b n‖ * rad Q R M ^ n ≤ (1 / 2 : ℝ) ^ n := by
  obtain rfl|hn := n.eq_zero_or_pos
  · simp [hr.zero]
  have c := general_bound h hb hR hM (fun j _ => norm_nonneg (b j))
    (by rw [hr.one,norm_one]) (hr.magnitude u w) n hn
  refine (mul_le_mul_of_nonneg_right c (pow_nonneg (rad_pos Q R M).le _)).trans ?_
  rw [← mul_pow]
  have := growth_pos Q
  have v : (8 * growth Q * max 1 (max R M)) * rad Q R M = 1/2 := by
    unfold rad
    field_simp
  rw [v]

theorem convergence (h : Returns e Q) (hb : Condition Q)
    (hr : Recursion a μ b) (w : ∀ n : ℕ, 2 ≤ n → e (n-1) ≤ ‖μ^n - μ‖)
    (hR : 0 < R) (hM : 0 < M)
    (u : ∀ j : ℕ, 2 ≤ j → ‖a j‖ ≤ R * M^(j-2)) :
    Converges b :=
  ⟨_,rad_pos Q R M,Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg (rad_pos _ _ _).le _))
    (geometric h hb hr w hR hM u)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))⟩

end Brjuno
end
end ANNS.ChapterIII.Dynamics
