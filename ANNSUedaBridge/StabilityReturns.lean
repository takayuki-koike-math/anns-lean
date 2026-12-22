module

public import ANNSUedaBridge.StabilityHarmonics

/-! # ANNS III.3.11. All small divisors simultaneously, relative to the displacement of the angle. -/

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


theorem finite_returns (h : Irrational α) (C : ℝ) (N : ℕ) :
    ∀ᶠ β : ℝ in 𝓝 α, ∀ j ∈ Icc 1 N, C * (β-α) < gap (rot β) j * (j:ℝ)^2 := by
  apply (eventually_all_finite (finite_Icc 1 N)).mpr
  intro j hj
  have u : 0 < j := hj.1
  have m : 0 < gap (rot α) j :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((irrational_iff α).mpr h j u))
  have a : Continuous (fun β : ℝ => C*(β-α)) := by fun_prop
  have t : Continuous (fun β : ℝ => gap (rot β) j * (j:ℝ)^2) :=
    (gap_continuous j).mul continuous_const
  exact (a.continuousAt (x:=α)).eventually_lt (t.continuousAt (x:=α))
    (by simpa using mul_pos m (pow_pos (show (0:ℝ) < j by positivity) 2))

theorem right_gaps (h : Irrational α) (hC : 0 < C) :
    ∀ᶠ q in atTop, ∀ j : ℕ, 0 < j →
      C * (rightAngle α q - α) ≤ gap (rot (rightAngle α q)) j * (j:ℝ)^2 := by
  obtain ⟨c,hc,w⟩ := large_returns
  obtain ⟨N,hN⟩ := exists_nat_gt (C*2 / c)
  filter_upwards [eventually_gt_atTop 0,(right_tendsto α).eventually (finite_returns h C N)]
    with q hq u
  intro j hj
  by_cases a : j ≤ N
  · exact (u j ⟨hj,a⟩).le
  have b := (div_lt_iff₀ hc).mp (hN.trans (Nat.cast_lt.mpr (lt_of_not_ge a)))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < q by positivity)
  calc
    _ ≤ C * 2 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (right_bound α hq).2 hC.le
    _ ≤ j * c := b.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left (w α q j hq hj)
      (Nat.cast_nonneg j)).trans_eq (by ring)

end Stability
end
end ANNS.ChapterIII.Dynamics
