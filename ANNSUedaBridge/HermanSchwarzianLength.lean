module

public import ANNSUedaBridge.HermanSchwarzianBase

/-! # ANNS III.3.11. The adjacent displacement near the shortest interval. -/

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
theorem FlatReturn.offset_near (d : FlatReturn V H θ n x E u) (r : u ≤ 1/2)
    (p : a < x) (l : x-2*minLength V θ n x ≤ a) :
    |offsetAt (lap V θ n) a - minLength V θ n x| ≤ 8*u*minLength V θ n x := by
  obtain ⟨v,h,j⟩ := lap_mvt d.arc.smooth θ n p
  have b := d.first_near (a:=v) r (abs_le.mpr (by constructor <;> linarith [h.1,h.2]))
  have e : offsetAt (lap V θ n) a - minLength V θ n x =
      (1-velocity V (delay θ n) v)*(x-a) := by
    unfold minLength offsetAt
    linear_combination -j
  rw [e,abs_mul,abs_sub_comm,abs_of_pos (sub_pos.mpr p)]
  apply (mul_le_mul b (show x-a ≤ 2*minLength V θ n x by linarith) (sub_nonneg.mpr p.le)
    (by linarith [d.orbit.small])).trans_eq
  ring

theorem FlatReturn.before (d : FlatReturn V H θ n x E u) (r : u ≤ 1/16) :
    (lap V θ n:CircleDeg1Lift) (x-2*minLength V θ n x) < x := by
  have p := d.orbit.pos
  have j := (abs_le.mp (d.offset_near (by linarith) (by linarith) le_rfl)).2
  rw [offsetAt] at j
  nlinarith
end Herman
end
end ANNS.ChapterIII.Dynamics
