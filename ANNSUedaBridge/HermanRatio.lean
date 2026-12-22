module

public import ANNSUedaBridge.HermanHeightBound

/-! # ANNS III.3.11. Growth relative to the complete denominator. -/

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
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}
open ANNS.ChapterI
variable {v : ℕ → ℝ}

theorem cap_factor (p : 0 ≤ x) (u : y ≤ 1) (l : y ≤ x) :
    (1+y/8) * (1+x/4) ≤ 1+x/2 := by
  linarith only [p,l,mul_le_mul_of_nonneg_right u p]

theorem ratio_gain (p : 1 ≤ C) (s : 4 ≤ t) (j : 0 ≤ L) (f : L ≤ C*t) (v : 8*C ≤ r) :
    (1+min L 1/8) * (r/t) ≤ action L r / (t+L) := by
  let x := min L (4*C)
  let y := min L 1
  have b : y ≤ 1 := min_le_right _ _
  have u : 0 ≤ x := le_min j (by linarith)
  have w : 0 ≤ y := le_min j zero_le_one
  have a : x ≤ L := min_le_left _ _
  have z : x ≤ 4*C := min_le_right _ _
  have l : y ≤ x := le_min (min_le_left _ _) (by linarith)
  have ht : 0 < t := by linarith
  have hr : 0 ≤ r := by linarith
  have i : t+L ≤ (1+x/4)*t := by
    dsimp [x]
    rcases min_choice L (4*C) with e|e <;> rw [e]
    · linarith [mul_le_mul_of_nonneg_left s j]
    · linarith
  rw [← mul_div_assoc,div_le_div_iff₀ ht (by linarith)]
  calc
    _ ≤ (1+y/8)*r*((1+x/4)*t) := mul_le_mul_of_nonneg_left i (by change 0 ≤ (1+y/8)*r;positivity)
    _ = ((1+y/8)*(1+x/4)*r)*t := by ring
    _ ≤ ((1+x/2)*r)*t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cap_factor u b l) hr) ht.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (linear_gain u a (by linarith)) ht.le

end Herman
end
end ANNS.ChapterIII.Dynamics
