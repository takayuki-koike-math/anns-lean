module

public import ANNSUedaBridge.SchroederRotationGaps

/-! # ANNS III.3.10(ii). The lower bound from I.1.6 and the chord estimate (247) -/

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

open SmallCycles
variable {θ : ℝ}

/-- The lower bound in (247) at the return n θ, with the nearest integer explicit. -/
theorem gap_lower (θ : ℝ) (n : ℕ) :
    4 * |n * θ - round (n * θ)| ≤ gap (rot θ) n := by
  let x := n * θ - round (n*θ)
  have t : |x| ≤ 1/2 := abs_sub_round _
  have h : Real.pi * |x| ≤ Real.pi / 2 := by
    simpa only [← div_eq_mul_one_div] using mul_le_mul_of_nonneg_left t Real.pi_pos.le
  have hs := Real.mul_le_sin (by positivity) h
  have e : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * |x|)| := by
    rcases le_total 0 x with q|q
    · rw [abs_of_nonneg q]
    rw [abs_of_nonpos q,mul_neg,Real.sin_neg,abs_neg]
  rw [gap_angle θ n (round (n*θ)),e]
  calc
    4 * |x| = 2 * (2 / Real.pi * (Real.pi * |x|)) := by
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans (le_abs_self _)) (by norm_num)

theorem gap_diophantine (h : ANNS.ChapterI.Diophantine θ) :
    ∃ C τ : ℝ, 0 < C ∧ 1 < τ ∧ ∀ n : ℕ, 0 < n → C / n^τ ≤ gap (rot θ) n := by
  obtain ⟨C,hC,τ,hτ,u⟩ := h
  refine ⟨4*C,τ,by positivity,hτ,fun n hn => ?_⟩
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (u n hn (round (n*θ))) (by norm_num)).trans (gap_lower _ _)

end Schroeder

end
end ANNS.ChapterIII.Dynamics
