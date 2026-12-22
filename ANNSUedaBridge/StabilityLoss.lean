module

public import ANNSUedaBridge.StabilityReserve

/-! # ANNS III.3.11. An exponential loss tending to one. -/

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
namespace Stability
open SiegelMajorant Brjuno
variable {e : ℕ → ℝ} {K : ℝ} {i j k n N : ℕ}


def loss (K : ℝ) : ℝ := Real.exp (8 * Real.log 4 / K)
theorem loss_pos (K : ℝ) : 0 < loss K := Real.exp_pos _

theorem Spaced.bounds (h : Spaced e K) (N n : ℕ) :
    0 ≤ potential e K N n ∧ potential e K N n ≤
      8 * Real.log 4 / K * n * (1 - 1 / 2^N) := by
  have hK := h.pos
  induction N with
  | zero => simp [potential]
  | succ i ih =>
    rw [potential]
    have u := fee_nonneg hK i
    refine ⟨add_nonneg ih.1 (mul_nonneg u (budget_nonneg _ _ _)),?_⟩
    refine (add_le_add ih.2 (mul_le_mul_of_nonneg_left
      (budget_linear (size_pos hK i) _ _) u)).trans ?_
    apply le_of_eq
    rw [fee,size,pow_succ]
    field_simp
    ring

theorem Spaced.upper (h : Spaced e K) (N n : ℕ) :
    Real.exp (potential e K N n) ≤ loss K ^ n := by
  rw [loss,← Real.exp_natCast_mul,mul_comm (n:ℝ)]
  apply Real.exp_le_exp.mpr
  have z := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have hK := h.pos
  exact (h.bounds N n).2.trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

end Stability
end
end ANNS.ChapterIII.Dynamics
