module

public import ANNSUedaBridge.HermanLevelsLog

/-! # ANNS III.3.11. Pointwise bounds in terms of the lengths of the iterated intervals. -/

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
def localScale (V : CircleDeg1Liftˣ) (t a : ℝ) (i : ℕ) := t * velocity V i a

theorem Shortest.speed_bound (d : Shortest V H θ n x M) (s : SlopeBound V L)
    (h : j ≤ delay θ (n+1)) (a : ℝ) :
    localScale V (minLength V θ n x) a j ≤ Real.exp (3*L) *
      offsetAt (lap V θ n) ((V:CircleDeg1Lift)^[j] a) := by
  let f := (V:CircleDeg1Lift)
  let b := (lap V θ n:CircleDeg1Lift) a
  have o : a < b := d.right a
  have e := d.arc.smooth
  obtain ⟨y,l,t⟩ := exists_hasDerivAt_eq_slope f^[j] (fun w => Real.exp (slopeSum V j w)) o
    (e.differentiable.continuous.iterate j).continuousOn
    (fun w _ => Denjoy.iterate_log V e.differentiable e.pos j w)
  have u : velocity V j a ≤ Real.exp (3*L) * ((f^[j] b - f^[j] a) / (b-a)) := by
    rw [← t,e.velocity_exp,← Real.exp_add,Real.exp_le_exp]
    exact sub_le_iff_le_add.mp
      (d.log_variation s h a (left_mem_Icc.mpr o.le) (Ioo_subset_Icc_self l))
  rw [localScale,offsetAt,d.arc.commute]
  calc
    _ ≤ (b-a)*velocity V j a :=
      mul_le_mul_of_nonneg_right (d.least a) (e.velocity_pos _ _).le
    _ ≤ _ := by
      have q := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr o.le)
      rwa [mul_left_comm (b-a),mul_div_cancel₀ _ (sub_pos.mpr o).ne'] at q
end Herman
end
end ANNS.ChapterIII.Dynamics
