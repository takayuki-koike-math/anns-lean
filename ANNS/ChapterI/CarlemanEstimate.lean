module

public import ANNS.ChapterI.CarlemanCost

/-! # Absorb lower order terms at large parameter, with unscaled error off the positive region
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

def quantity (φ : Scalar n) (s : ℝ) (u : Scalar n) (x : X n) :=
  min 1 (max 0 (φ x + s)) * (u x)^2

theorem quantity_nonneg (φ : Scalar n) (s : ℝ) (u : Scalar n) (x : X n) :
    0 ≤ quantity φ s u x := mul_nonneg (le_min zero_le_one (le_max_left _ _)) (sq_nonneg _)

theorem quantity_le (φ : Scalar n) (s : ℝ) (u : Scalar n) (x : X n) (ht : 1 ≤ τ) :
    quantity φ s u x ≤ cost τ (lift φ s τ u) x := by
  by_cases h : φ x + s ≤ 0
  · simpa [quantity,max_eq_left h] using cost_nonneg τ (lift φ s τ u) x
  have h₁ : 1 ≤ weight φ s τ x :=
    Real.one_le_exp (mul_nonneg (by linarith) (not_le.mp h).le)
  refine (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans ?_
  refine le_add_of_nonneg_of_le (size_nonneg _) ?_
  unfold lift
  rw [mul_pow]
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h₁)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))

theorem main_estimate (ha : Regular a) (hp : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u)
    (hG : Good a φ H B x) (hB : 0 < B) (s : ℝ) (ht : 1 ≤ τ)
    (v : Scalar n) (hv : v = lift φ s τ u) :
    2*τ*(div (boundary a φ H τ v) x + cost τ v x) ≤
      (weight φ s τ x)^2 * (op a u x)^2 + B * cost τ v x := by
  have h := pointwise ha hp s τ H hu x v hv
  rw [mul_pow] at h
  refine le_trans ?_ (h.trans (add_le_add le_rfl ?_))
  · apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold cost
    rw [← add_assoc]
    refine add_le_add (add_le_add le_rfl (hG.1.1 _)) ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) hG.1.2) (sq_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (size_nonneg (dx v x))) hB.le)
    linarith only [mul_le_mul_of_nonneg_right hG.2.1 (mul_nonneg (sq_nonneg τ) (sq_nonneg (v x)))]

end ANNS.Carleman
