module

public import ANNS.ChapterI.CarlemanComponents
public import ANNS.ChapterI.CarlemanJetSize

/-! # Nondivergence principal part differs by a locally bounded first order term
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}
variable {ι : Type*} [Fintype ι] {f : ι → Scalar n} {K H B s τ : ℝ}

def correction (a : Mat n) (x : X n) : ℝ := ∑ i,∑ k,|d i (a i k) x|

theorem continuous_correction (ha : Regular a) : Continuous (correction a) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
    (d_smooth i (ha.1 i k)).continuous.abs

theorem lower_bound (a : Mat n) (f : ι → Scalar n) (x : X n) (j : ι) :
    |∑ i,∑ k,d i (a i k) x * d k (f j) x| ≤ correction a x * amplitude f x := by
  unfold correction
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (partial_bound _ _ _ _) (abs_nonneg _)

end ANNS.Carleman
