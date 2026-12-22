module

public import ANNSUedaBridge.HermanTaylorCorrection

/-! # ANNS III.3.11. One corrected step pays only the scale times the flatness. -/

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
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r d K C : ℝ}
variable {R : ℝ}
theorem TaylorControl.correct (d : TaylorControl V F r K) (x : ℝ)
    (p : 0 < R) (o : 0 < s) (v : s ≤ u) (q : u ≤ 1)
    (h : s*R < r) (l : ‖w‖ ≤ R) (j : ‖localStep V F x s w‖ ≤ R+1)
    (m : b = a+quadraticJet V x s) (z : |b| ≤ u) :
    ‖corrected b (localStep V F x s w) - corrected a w‖ ≤
      u*errorCost K R*s := by
  have k := d.pos
  have i := localCost_pos k p
  have t := o.trans_le v
  apply (corrected_error m _ _).trans
  have y := d.local_error x o ((mul_le_mul_of_nonneg_left l o.le).trans_lt h)
  have e := d.step_near x o (v.trans q) h l
  calc
    _ ≤ K*(u*s)*R^3 + u*(s*localCost K R)*(2*R+1) := by
      refine add_le_add (y.trans ?_) ?_
      · rw [sq]
        gcongr
      · have f : ‖localStep V F x s w‖ + ‖w‖ ≤ 2*R+1 := by linarith
        gcongr
    _ = _ := by unfold errorCost; ring
end Herman
end
end ANNS.ChapterIII.Dynamics
