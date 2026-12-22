module

public import ANNSUedaBridge.HermanQuotientControl

/-! # ANNS III.3.11. Both real returns in the common length scale. -/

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
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem ReturnPair.iterate_scale (q : ReturnPair P Q F G R b d) (k : ℕ) (y : ℝ) :
    (scaled P F)^[k] ((y / firstLength P:ℝ):ℂ) =
      ((((P:CircleDeg1Lift)^k) y / firstLength P:ℝ):ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih,q.axis_scale,pow_succ',CircleDeg1Lift.mul_apply]

def realCrossing (P Q : CircleDeg1Liftˣ) (A : ℝ ≃o ℝ) (k : ℕ) (y : ℝ) :=
  ((P:CircleDeg1Lift)^k) ((Q:CircleDeg1Lift) (A.symm (-y))) / firstLength P

theorem Compatible.crossing_axis (c : Compatible P B A) (a : PeriodChart P F B r)
    (q : ReturnPair P Q F G R b d) (l : -y ∈ longInterval) (k : ℕ) :
    crossing P F G B k y = (realCrossing P Q A k y:ℂ) := by
  have t := c.match_at a l
  rw [ofReal_neg] at t
  rw [crossing,realCrossing,← q.iterate_scale]
  congr 1
  rw [scaled,← t,q.other,ofReal_div]
end Herman
end
end ANNS.ChapterIII.Dynamics
