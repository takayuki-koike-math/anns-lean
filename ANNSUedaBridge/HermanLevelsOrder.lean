module

public import ANNSUedaBridge.HermanLevelsMinimum

/-! # ANNS III.3.11. A closest return and the next return straddle the base point. -/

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
/-- m is the physical length at the chosen base point.
It need not be comparable with the largest displacement. -/
def minLength (V : CircleDeg1Liftˣ) (θ : ℝ) (n : ℕ) (x : ℝ) := offsetAt (lap V θ n) x

theorem Shortest.lower (d : Shortest V H θ n x M) : 0 < minLength V θ n x :=
  d.arc.offset_pos d.positive x

theorem Shortest.upper (d : Shortest V H θ n x M) : 0 < M :=
  d.lower.trans_le (d.short x)

theorem Shortest.right (d : Shortest V H θ n x M) (y : ℝ) :
    y < (lap V θ n:CircleDeg1Lift) y :=
  sub_pos.mp (d.arc.offset_pos d.positive y)

theorem Shortest.left (d : Shortest V H θ n x M) (y : ℝ) :
    (lap V θ (n+1):CircleDeg1Lift) y < y := by
  rw [← (toOrderIso H).lt_iff_lt,coe_toOrderIso,d.arc.lap_formula,signedError_ratio d.arc.irr]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_neg_of_pos (alpha_pos d.arc.irr _)) d.positive)

theorem Shortest.cross (d : Shortest V H θ n x M) (y : ℝ) :
    y < (lap V θ n:CircleDeg1Lift) ((lap V θ (n+1):CircleDeg1Lift) y) := by
  rw [← (toOrderIso H).lt_iff_lt,coe_toOrderIso,d.arc.lap_formula,d.arc.lap_formula,
    signedError_ratio d.arc.irr]
  nlinarith [mul_lt_mul_of_pos_right (alpha_lt θ (n+1)) d.positive]
end Herman
end
end ANNS.ChapterIII.Dynamics
