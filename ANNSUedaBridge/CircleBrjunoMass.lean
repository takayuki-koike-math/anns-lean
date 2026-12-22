module

public import ANNSUedaBridge.CircleBrjunoCutoff

/-! # ANNS III.3.11. Charging the shrinking widths to the terms of (255). -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}

theorem level_sum (i : ℕ) :
    ∑ j ∈ Finset.range (i+1), level j ≤ 3 * level i := by
  have h := geom_sum_mul (3/2:ℝ) (i+1)
  rw [pow_succ] at h
  unfold level
  linarith

theorem sums_to_last (s : Finset ℕ) (hx : 0 ≤ x) (h : ∀ i ∈ s, level i ≤ x) :
    ∑ i ∈ s, level i ≤ 3*x := by
  rcases s.eq_empty_or_nonempty with w|w
  · rw [w,Finset.sum_empty]; positivity
  let j := s.max' w
  have l : s ⊆ Finset.range (j+1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s i hi))
  exact (Finset.sum_le_sum_of_subset_of_nonneg l (fun i _ _ => (level_pos i).le)).trans
    ((level_sum j).trans (mul_le_mul_of_nonneg_left (h _ (s.max'_mem w)) (by norm_num)))

theorem at_slot (h : Irrational θ) (s : Finset ℕ) (j : ℕ) :
    ∑ i ∈ s with slot θ i = j, level i / cutoff θ i ≤ 3 * weight (denoms θ) j := by
  have w (i : ℕ) (hi : i ∈ s.filter (fun i => slot θ i = j)) : slot θ i = j :=
    (Finset.mem_filter.mp hi).2
  have t := sums_to_last (s.filter (fun i => slot θ i = j))
    (Real.log_nonneg (den_one θ (j+1))) (fun i hi => by rw [← w i hi]; exact (above h i).le)
  have v := div_le_div_of_nonneg_right t (den_pos θ j).le
  rw [Finset.sum_div,mul_div_assoc] at v
  exact (Finset.sum_congr rfl (fun i hi => by rw [cutoff,w i hi])).le.trans v

theorem sum_div (h : Irrational θ) (hb : IsBrjuno θ) (s : Finset ℕ) :
    ∑ i ∈ s, level i / cutoff θ i ≤ 3 * ∑' j, weight (denoms θ) j := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image (slot θ)) (g := slot θ)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine (Finset.sum_le_sum (fun i _ => at_slot h s i)).trans ?_
  rw [← Finset.mul_sum]
  have b : Summable (weight (denoms θ)) := (isBrjuno_iff θ).mp hb
  exact mul_le_mul_of_nonneg_left (b.sum_le_tsum _ (fun i _ => (returns h).weight_nonneg i))
    (by norm_num)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
