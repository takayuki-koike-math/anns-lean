module

public import ANNSUedaBridge.HermanSchwarzianOrder

/-! # ANNS III.3.11. The derivative of the second return at the same base. -/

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
theorem FlatReturn.mean_next (d : FlatReturn V H θ n x E u) (r : u ≤ 1/16) :
    ∃ v ∈ Ioo x ((lap V θ n:CircleDeg1Lift) x), |velocity V (delay θ (n+1)) v - 1| ≤ 8*u := by
  obtain ⟨v,h,e⟩ := lap_mvt d.arc.smooth θ (n+1) (d.minimum.choose_spec.right x)
  have t := d.offset_near (by linarith) (d.minimum.choose_spec.left x) (d.location r).le
  rw [d.arc.lap_commute] at e
  have w : offsetAt (lap V θ n) ((lap V θ (n+1):CircleDeg1Lift) x) - minLength V θ n x =
      (velocity V (delay θ (n+1)) v - 1) * minLength V θ n x := by
    unfold minLength offsetAt
    linear_combination e
  rw [w,abs_mul,abs_of_pos d.orbit.pos] at t
  exact ⟨v,h,le_of_mul_le_mul_right t d.orbit.pos⟩

theorem FlatReturn.next_velocity (d : FlatReturn V H θ n x E u) (r : u ≤ 1/16) :
    |velocity V (delay θ (n+1)) x - 1| ≤ 16*u := by
  obtain ⟨v,h,l⟩ := d.mean_next r
  have a : |x-v| ≤ 2*minLength V θ n x := by
    unfold minLength offsetAt
    rw [abs_of_neg (sub_neg.mpr h.1)]
    linarith [h.1,h.2]
  have w := d.orbit.velocity_near le_rfl (by linarith) a
  have t : velocity V (delay θ (n+1)) v ≤ 2 := by linarith [abs_le.mp l]
  apply (abs_sub_le _ (velocity V (delay θ (n+1)) v) _).trans
  nlinarith [d.orbit.small]
end Herman
end
end ANNS.ChapterIII.Dynamics
