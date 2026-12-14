module

public import ANNS.ChapterI.CarlemanSystemEstimate

/-! # The real first jet controls all values and all partial derivatives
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

def amplitude (f : ι → Scalar n) (x : X n) := √(∑ j,cost 1 (f j) x)

theorem amplitude_sq (f : ι → Scalar n) (x : X n) :
    amplitude f x ^ 2 = ∑ j,cost 1 (f j) x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ cost_nonneg _ _ _)

theorem value_bound (f : ι → Scalar n) (x : X n) (j : ι) :
    |f j x| ≤ amplitude f x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have he : (f j x)^2 ≤ cost 1 (f j) x := by
    simp [cost,size_nonneg]
  exact he.trans (Finset.single_le_sum (f := fun k ↦ cost 1 (f k) x)
    (fun _ _ ↦ cost_nonneg _ _ _) (Finset.mem_univ j))

theorem partial_bound (f : ι → Scalar n) (x : X n) (j : ι) (k : Fin n) :
    |d k (f j) x| ≤ amplitude f x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have he : (d k (f j) x)^2 ≤ size (dx (f j) x) := Finset.single_le_sum
    (f := fun i ↦ (dx (f j) x i)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have he' : size (dx (f j) x) ≤ cost 1 (f j) x := le_add_of_nonneg_right (by positivity)
  exact he.trans (he'.trans (Finset.single_le_sum (f := fun i ↦ cost 1 (f i) x)
    (fun _ _ ↦ cost_nonneg _ _ _) (Finset.mem_univ j)))

theorem of_op_bound {C : ℝ}
    (h : ∀ j,|op a (f j) x| ≤ C * amplitude f x) :
    Inequality a f (Fintype.card ι * C^2) x := by
  unfold Inequality
  calc
    _ ≤ ∑ _ : ι,(C * amplitude f x)^2 := Finset.sum_le_sum fun j _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = _ := by simp [mul_pow,amplitude_sq,mul_assoc]

end ANNS.Carleman
