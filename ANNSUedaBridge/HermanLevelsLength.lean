module

public import ANNSUedaBridge.HermanLevelsFactor

/-! # ANNS III.3.11. The interval length budget through the next denominator. -/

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
theorem Circuit.offset_pos (c : Circuit V H θ) (j : 0 < signedError θ n) (x : ℝ) :
    0 < offsetAt (lap V θ n) x := by
  rw [offsetAt,sub_pos,← (toOrderIso H).lt_iff_lt,coe_toOrderIso,c.lap_formula]
  exact lt_add_of_pos_right _ j

theorem Circuit.commute (c : Circuit V H θ) (n i : ℕ) (x : ℝ) :
    (lap V θ n:CircleDeg1Lift) ((V:CircleDeg1Lift)^[i] x) =
      (V:CircleDeg1Lift)^[i] ((lap V θ n:CircleDeg1Lift) x) := by
  apply (toOrderIso H).injective
  rw [coe_toOrderIso,c.lap_formula,Denjoy.factor_iterate c.step,Denjoy.factor_iterate c.step,
    c.lap_formula,add_right_comm]

theorem Circuit.return_sum (c : Circuit V H θ) (n : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (delay θ (n+1)), offsetAt (lap V θ n) ((V:CircleDeg1Lift)^[i] x) ≤ 3 :=
  sum_offset c.step (c.lap_formula n) (delay_reduced c.irr _) (delay_pos c.irr _)
    (signed_small c.irr _) ((le_abs_self _).trans_lt (error_upper c.irr n)) x

theorem Circuit.levels (c : Circuit V H θ) (n : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (delay θ (n+1)),
      ((V:CircleDeg1Lift)^[i] ((lap V θ n:CircleDeg1Lift) x) - (V:CircleDeg1Lift)^[i] x) ≤ 3 := by
  simpa only [offsetAt,c.commute] using c.return_sum n x
end Herman
end
end ANNS.ChapterIII.Dynamics
