module

public import ANNSUedaBridge.HermanLevelsSlope

/-! # ANNS III.3.11. Distortion through the whole return tower. -/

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
open Finset

theorem Shortest.log_variation (d : Shortest V H θ n x M) (s : SlopeBound V L)
    (h : j ≤ delay θ (n+1)) (a : ℝ)
    (l : u ∈ Icc a ((lap V θ n:CircleDeg1Lift) a))
    (o : v ∈ Icc a ((lap V θ n:CircleDeg1Lift) a)) :
    slopeSum V j u - slopeSum V j v ≤ 3*L := by
  rw [slopeSum,slopeSum,← Finset.sum_sub_distrib]
  let b := (lap V θ n:CircleDeg1Lift) a
  let f := (V:CircleDeg1Lift)
  have p (i : ℕ) : Monotone f^[i] := f.monotone.iterate i
  calc
    _ ≤ ∑ i ∈ Finset.range j, L * (f^[i] b - f^[i] a) := by
      refine sum_le_sum fun i _ =>
        (le_abs_self _).trans ((s.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ s.val))
      have e : u ∈ Icc a b := l
      have t : v ∈ Icc a b := o
      change |f^[i] u - f^[i] v| ≤ f^[i] b - f^[i] a
      exact abs_le.mpr ⟨by linarith [(p i) e.1,(p i) t.2],by linarith [(p i) e.2,(p i) t.1]⟩
    _ ≤ ∑ i ∈ Finset.range (delay θ (n+1)), L * (f^[i] b - f^[i] a) :=
      sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ =>
        mul_nonneg s.val (sub_nonneg.mpr ((p i) (d.right a).le)))
    _ ≤ 3*L := by
      rw [← mul_sum,mul_comm]
      exact mul_le_mul_of_nonneg_right (d.arc.levels n a) s.val
end Herman
end
end ANNS.ChapterIII.Dynamics
