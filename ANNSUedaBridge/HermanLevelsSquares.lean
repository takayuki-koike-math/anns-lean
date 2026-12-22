module

public import ANNSUedaBridge.HermanLevelsBudget

/-! # ANNS III.3.11. Uniform square-sum bound in terms of the maximal return length. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
theorem ScaleControl.positive (d : ScaleControl V k t E M) (a : ℝ) (i : ℕ) :
    0 < localScale V t a i := mul_pos d.pos (d.smooth.velocity_pos _ _)

theorem ScaleControl.partial (d : ScaleControl V k t E M) (a : ℝ) (h : j ≤ k) :
    ∑ i ∈ Finset.range j, localScale V t a i ≤ E := by
  apply le_trans _ (d.total a)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => (d.positive a i).le)

theorem ScaleControl.squares (d : ScaleControl V k t E M) (a : ℝ) (h : j ≤ k) :
    ∑ i ∈ Finset.range j, (localScale V t a i)^2 ≤ E^2*M := by
  calc
    _ ≤ ∑ i ∈ Finset.range j, (E*M)*localScale V t a i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (d.bound a i ((Finset.mem_range.mp hi).trans_le h))
        (d.positive _ _).le
    _ ≤ (E*M)*E := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (d.partial a h) (mul_pos d.rate d.upper).le
    _ = _ := by ring

theorem localScale_start (V : CircleDeg1Liftˣ) (t a : ℝ) :
    localScale V t a 0 = t := by simp [localScale,velocity]
end Herman
end
end ANNS.ChapterIII.Dynamics
