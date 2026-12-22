module

public import ANNSUedaBridge.HermanRowsUniform
public import ANNS.ChapterIII.CircleDenjoy

/-! # ANNS III.3.11. A uniform bound on the sum of lengths of positive return intervals. -/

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
def offsetAt (P : CircleDeg1Liftˣ) (x : ℝ) := (P:CircleDeg1Lift) x - x

theorem offset_period (P : CircleDeg1Liftˣ) : Periodic (offsetAt P) 1 := by
  intro x
  rw [offsetAt,map_add_one,add_sub_add_right_eq_sub,offsetAt]

theorem offset_cont (P : CircleDeg1Liftˣ) : Continuous (offsetAt P) :=
  (toOrderIso P).continuous.sub continuous_id

open Denjoy

/-- The first q images of a segment of positive displacement below
1/q in the factor coordinate have total length at most three. -/
theorem sum_offset (h : ∀ w, (H:CircleDeg1Lift) ((V:CircleDeg1Lift) w) =
    (H:CircleDeg1Lift) w + α)
    (l : ∀ w, (H:CircleDeg1Lift) ((P:CircleDeg1Lift) w) = (H:CircleDeg1Lift) w + u)
    (e : IsCoprime p (k:ℤ)) (d : 0 < k)
    (j : |(k:ℝ)*α - p| < 1 / (k:ℝ)) (o : u < 1 / (k:ℝ)) (x : ℝ) :
    ∑ i ∈ Finset.range k, offsetAt P ((V:CircleDeg1Lift)^[i] x) ≤ 3 := by
  obtain ⟨a,b,g⟩ := e
  have r : (0:ℝ) < k := by exact_mod_cast d
  have t := (lt_div_iff₀ r).mp o
  rw [← grid_sum V g d (offset_period P) x 0]
  let X := grid V p a k x
  calc
    _ ≤ ∑ i ∈ Finset.range k, (X (i + (0:ℤ) + (3:ℤ)) - X (i+0)) := by
      refine Finset.sum_le_sum fun i _ => sub_le_sub ?_ le_rfl
      have l₁ := (abs_lt.mp (grid_error h g d j x (i+(0:ℤ)))).2
      have l₂ := (abs_lt.mp (grid_error h g d j x (i+(0:ℤ)+3))).1
      push_cast at l₁ l₂
      apply (toOrderIso H).le_iff_le.mp
      rw [coe_toOrderIso,l]
      unfold X
      simp only [add_zero] at *
      apply le_of_mul_le_mul_left _ r
      linarith only [t,l₁,l₂]
    _ = 3 := by simpa only [Nat.cast_ofNat] using grid_width (grid_period V p a d x) 0 3
end Herman
end
end ANNS.ChapterIII.Dynamics
