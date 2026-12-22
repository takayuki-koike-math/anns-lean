module

public import ANNSUedaBridge.StabilityQuadratic

/-! # ANNS III.3.11. An explicit sequence approaching an angle from the right. -/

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


/-- The denominator is positive in all estimates. -/
def rightAngle (α : ℝ) (q : ℕ) : ℝ := (⌊(q:ℝ)*α⌋ + Real.sqrt 2) / (q:ℝ)

theorem right_bound (α : ℝ) (hq : 0 < q) :
    α < rightAngle α q ∧ (rightAngle α q - α) * q ≤ 2 := by
  have hq' : (0:ℝ) < q := by positivity
  have h : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have u : Real.sqrt 2 ≤ 2 := by norm_num
  unfold rightAngle
  constructor
  · rw [lt_div_iff₀ hq']
    linarith [Int.lt_floor_add_one ((q:ℝ)*α)]
  rw [sub_mul,div_mul_cancel₀ _ hq'.ne']
  linarith [Int.floor_le ((q:ℝ)*α)]

theorem right_tendsto (α : ℝ) : Tendsto (rightAngle α) atTop (𝓝 α) := by
  have a : Tendsto (fun q : ℕ => α + 2 / (q:ℝ)) atTop (𝓝 α) := by
    have u : Tendsto (fun q : ℕ => (2:ℝ) / q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using u.const_add α
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
  · filter_upwards [eventually_gt_atTop 0] with q hq using (right_bound α hq).1.le
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ (by positivity : 0 < (q:ℝ))).mpr (right_bound α hq).2)

end Stability
end
end ANNS.ChapterIII.Dynamics
