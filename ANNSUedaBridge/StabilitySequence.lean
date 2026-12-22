module

public import ANNSUedaBridge.StabilityReturns

/-! # ANNS III.3.11. One-sided approximation by angles with a controlled divisor bound. -/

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
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}


theorem right_sequence (h : Irrational α) (hC : 0 < C) :
    Tendsto (rightAngle α) atTop (𝓝[>] α) ∧
      ∀ᶠ q in atTop, Irrational (rightAngle α q) ∧
        ∀ j : ℕ, 0 < j → C * (rightAngle α q - α) ≤
          gap (rot (rightAngle α q)) j * (j:ℝ)^2 := by
  constructor
  · refine tendsto_inf.mpr ⟨right_tendsto α,tendsto_principal.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with q hq using (right_bound α hq).1
  filter_upwards [eventually_gt_atTop 0,right_gaps h hC] with q hq u
  exact ⟨right_irrational α hq,u⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
