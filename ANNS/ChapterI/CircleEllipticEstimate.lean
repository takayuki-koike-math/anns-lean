module

public import ANNS.ChapterI.CircleSobolevOperators
public import ANNS.ChapterI.CircleDerivativeRegularity

/-! # I.8.29 for all scalar elliptic operators on the circle

The leading coefficient is nowhere zero. Its actual smooth reciprocal,
the derivative inverse and compact interpolation give the a priori bound
for arbitrary smooth lower-order coefficients and every natural exponent.
No elliptic estimate is supplied as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem sobolevOperator_solve_top (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) (u : Space (k+(m+1))) :
    derivative k (m+1) u=multiplier k (reciprocal (a (Fin.last (m+1))) ha)
      (sobolevOperator k (m+1) a u-
        sobolevOperator k m (fun j ↦ a j.castSucc) (lower (Nat.le_succ (k+m)) u)) := by
  rw [sobolevOperator_top,add_sub_cancel_left,multiplier_reciprocal]

theorem scalarElliptic_rough (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    ∃ c : ℝ,0 < c ∧ ∀ u : Space (k+(m+1)),
      ‖u‖ ≤ c*(‖sobolevOperator k (m+1) a u‖+‖lower (Nat.le_succ (k+m)) u‖) := by
  let A := Real.sqrt (m+2)+1
  let R := sobolevOperator k m (fun j ↦ a j.castSucc)
  let M := multiplier k (reciprocal (a (Fin.last (m+1))) ha)
  have hA : 0 < A := by dsimp [A]; positivity
  let c := A*(‖M‖+‖M‖*‖R‖+1)
  have hc : 0 < c := mul_pos hA (by positivity)
  refine ⟨c,hc,?_⟩
  intro u
  let p := ‖sobolevOperator k (m+1) a u‖
  let w := ‖lower (Nat.le_succ (k+m)) u‖
  have hp : 0 ≤ p := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hd : ‖derivative k (m+1) u‖ ≤ ‖M‖*(p+‖R‖*w) := by
    rw [sobolevOperator_solve_top k m a ha]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (le_refl _) (R.le_opNorm _))) (norm_nonneg M))
  have hl : ‖lower (Nat.le_add_right k (m+1)) u‖ ≤ w := by
    have H := lower_norm_le (Nat.le_add_right k m) (lower (Nat.le_succ (k+m)) u)
    change ‖lower (Nat.le_add_right k m) (lower (Nat.le_succ (k+m)) u)‖ ≤ w at H
    rw [lower_trans] at H
    exact H
  have h : ‖u‖ ≤ A*(‖derivative k (m+1) u‖+‖lower (Nat.le_add_right k (m+1)) u‖) := by
    simpa only [A,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using derivative_apriori k (m+1) u
  have h' : ‖u‖ ≤ A*(‖M‖*(p+‖R‖*w)+w) :=
    h.trans (mul_le_mul_of_nonneg_left (add_le_add hd hl) hA.le)
  change ‖u‖ ≤ c*(p+w)
  apply h'.trans
  dsimp [c]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  nlinarith [mul_nonneg (norm_nonneg M) hp,mul_nonneg (mul_nonneg (norm_nonneg M) (norm_nonneg R)) hp,
    mul_nonneg (norm_nonneg M) hw]

theorem scalarElliptic_apriori (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    ∃ c : ℝ,0 < c ∧ ∀ u : Space (k+(m+1)),
      ‖u‖ ≤ c*(‖sobolevOperator k (m+1) a u‖+‖lower (Nat.le_add_right k (m+1)) u‖) := by
  obtain ⟨c,hc,hb⟩ := scalarElliptic_rough k m a ha
  obtain ⟨C,hC,hbound⟩ := CompactInterpolation.absorb
    (V := Space (k+(m+1))) (W := Space (k+m)) (H := Space k)
    (lower (k := k+m) (l := k+(m+1)) (Nat.le_succ (k+m)))
    (lower (k := k) (l := k+m) (Nat.le_add_right k m))
    (sobolevOperator k (m+1) a) (lower_compact (Nat.lt_succ_self (k+m))) (lower_injective _) hc hb
  refine ⟨C,hC,?_⟩
  intro u
  have H := hbound u
  change ‖u‖ ≤ C*(‖sobolevOperator k (m+1) a u‖+
    ‖lower (Nat.le_add_right k m) (lower (Nat.le_succ (k+m)) u)‖) at H
  rw [lower_trans] at H
  exact H

end ANNS.CircleSobolev
