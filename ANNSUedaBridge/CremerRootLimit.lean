module

public import ANNSUedaBridge.CremerLogSqueeze

/-! # ANNS III.3.15. The root in (256) tends to one for Diophantine multipliers. -/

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
theorem root_limit (j : ANNS.ChapterI.Diophantine θ) (p : 2 ≤ d) :
    Tendsto (bound d (rot θ)) atTop (𝓝 1) := by
  obtain ⟨C,τ,h,v,t⟩ := Schroeder.gap_diophantine j
  have q := eventually_gt_atTop (0:ℕ)
  have y := (polynomial_index C τ).neg
  rw [neg_zero] at y
  have z : Tendsto (fun n : ℕ => Real.log (bound d (rot θ) n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' y (constant_index (Real.log 2)) ?_ ?_
    · filter_upwards [q] with n l
      exact (log_squeeze p l (rot_norm _) h v (t n l)).2.1
    filter_upwards [q] with n l
    exact (log_squeeze p l (rot_norm _) h v (t n l)).2.2
  have w := z.rexp
  rw [Real.exp_zero] at w
  apply w.congr'
  filter_upwards [q] with n l
  exact Real.exp_log (log_squeeze p l (rot_norm _) h v (t n l)).1
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
