module

public import ANNSUedaBridge.HermanReserveLowWindow

/-! # ANNS III.3.11. An explicit constant for any prescribed positive tolerance. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {α β ε H : ℝ} {z : ℂ}

def payment : ℝ := 48*17*128^3

theorem cost_for (p : 0 < ε) :
    ∃ C : ℝ, 256 ≤ C ∧ payment * Real.exp (128-C) ≤ ε := by
  let C := 256 + payment/ε
  have u : 0 < payment := by unfold payment; norm_num
  refine ⟨C,le_add_of_nonneg_right (by positivity),?_⟩
  have t : payment/ε ≤ Real.exp (C-128) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold C
    linarith
  rw [show 128-C = -(C-128) by ring,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  rw [mul_comm ε]
  exact (div_le_iff₀ p).mp t

theorem WindowBound.buffer (a : WindowBound C α r H D) (c : 256 ≤ C) :
    1 ≤ padded α r - (α*H + 10) := by linarith [a.nonneg,a.gap]

theorem WindowBound.exponential (a : WindowBound C α r H D) (c : 256 ≤ C) :
    Real.exp D ^ 4 * Real.exp (1-2*Real.pi*(padded α r - (α*H + 10))) ≤
      Real.exp (128-C) := by
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  norm_num
  have l : 4 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  linarith only [mul_le_mul_of_nonneg_right l (zero_le_one.trans (a.buffer c)),a.gap,c]

end Herman
end
end ANNS.ChapterIII.Dynamics
