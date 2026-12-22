module

public import ANNSUedaBridge.HermanSchwarzianMaximum

/-! # ANNS III.3.11. Scaled composition laws along a long orbit. -/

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
variable {f g : ℝ → ℝ} {K : ℝ}
theorem schwarzian_iterate (s : SmoothPair V) (j : ℕ) (x : ℝ) :
    schwarzian (V:CircleDeg1Lift)^[j] x =
      ∑ i ∈ Finset.range j, schwarzian (V:CircleDeg1Lift) ((V:CircleDeg1Lift)^[i] x) *
        (velocity V i x)^2 := by
  induction j with
  | zero => simp [schwarzian_id]
  | succ j ih =>
    rw [iterate_succ' (V:CircleDeg1Lift) j,schwarzian_comp s.positiveAnalytic (s.iterate j),
      ih,Finset.sum_range_succ,add_comm]
    rfl

theorem scale_schwarzian (s : SmoothPair V) (j : ℕ) (t x : ℝ) :
    t^2 * schwarzian (V:CircleDeg1Lift)^[j] x =
      ∑ i ∈ Finset.range j, schwarzian (V:CircleDeg1Lift) ((V:CircleDeg1Lift)^[i] x) *
        (localScale V t x i)^2 := by
  rw [schwarzian_iterate s,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [localScale,mul_pow,mul_left_comm]

def bend (V : CircleDeg1Liftˣ) (j : ℕ) (t x : ℝ) :=
  t * nonlinearity (V:CircleDeg1Lift)^[j] x

theorem bend_zero (V : CircleDeg1Liftˣ) (t x : ℝ) : bend V 0 t x = 0 := by
  simp [bend,nonlinearity_id]

theorem bend_next (s : SmoothPair V) (j : ℕ) (t x : ℝ) :
    bend V (j+1) t x = bend V j t x +
      localScale V t x j * nonlinearity (V:CircleDeg1Lift) ((V:CircleDeg1Lift)^[j] x) := by
  rw [bend,iterate_succ' (V:CircleDeg1Lift) j,nonlinearity_comp s.positiveAnalytic (s.iterate j)]
  unfold bend localScale velocity
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
