module

public import ANNSUedaBridge.CremerPower

/-! # ANNS III.3.15. Direct logarithmic bounds from the Diophantine lower estimate. -/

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
namespace CremerMeasure
open MeasureTheory ANNS.ChapterIII.SmallCycles
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {θ A B C τ α : ℝ} {d n k N j : ℕ} {a : Angles} {μ : ℂ}
theorem logarithmic_bound (i : 0 < (n:ℝ)) (p : ‖μ‖ = 1)
    (h : 0 < C) (u : C/(n:ℝ)^τ ≤ Schroeder.gap μ n) :
    0 < ‖1-μ^n‖ ∧
    -( |Real.log C| + τ*Real.log (n:ℝ)) ≤ Real.log ‖1-μ^n‖ ∧
    Real.log ‖1-μ^n‖ ≤ Real.log 2 := by
  rw [Schroeder.gap,norm_sub_rev] at u
  have b := div_pos h (Real.rpow_pos_of_pos i τ)
  have e := Real.log_le_log b u
  rw [Real.log_div h.ne' (Real.rpow_pos_of_pos i τ).ne',Real.log_rpow i] at e
  refine ⟨b.trans_le u,by linarith [neg_le_abs (Real.log C)],Real.log_le_log (b.trans_le u) ?_⟩
  have t := norm_sub_le (1:ℂ) (μ^n)
  rw [norm_one,norm_pow,p,one_pow] at t
  linarith
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
