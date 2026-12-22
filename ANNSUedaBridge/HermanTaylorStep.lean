module

public import ANNSUedaBridge.HermanTaylorRescale

/-! # ANNS III.3.11. Analyticity and size of a normalized step. -/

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
def localCost (K R : ℝ) := K * (R^3 + R^2)

theorem localCost_pos (a : 0 < K) (p : 0 < R) : 0 < localCost K R := by
  unfold localCost
  positivity

theorem TaylorControl.step_hol (a : TaylorControl V F r K) (x : ℝ)
    (o : 0 < s) (h : s*‖w‖ < r) : AnalyticAt ℂ (localStep V F x s) w := by
  have t : (x:ℂ) + s*w ∈ closedBall (x:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,
      abs_of_pos o]
    exact h.le
  have q := (a.lift.disk_hol x _ t).comp (f:=fun z : ℂ => x + s*z)
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  exact ((q.sub analyticAt_const).div_const).div_const

theorem TaylorControl.step_near (a : TaylorControl V F r K) (x : ℝ)
    (o : 0 < s) (j : s ≤ 1) (h : s*R < r) (l : ‖w‖ ≤ R) :
    ‖localStep V F x s w - w‖ ≤ s*localCost K R := by
  have u := a.local_error x o ((mul_le_mul_of_nonneg_left l o.le).trans_lt h)
  have p := a.pos
  have v := norm_le_norm_sub_add (localStep V F x s w - w)
    ((quadraticJet V x s:ℂ)*w^2)
  apply v.trans
  rw [norm_mul,norm_pow]
  have t : 0 ≤ R := (norm_nonneg w).trans l
  calc
    _ ≤ K*s*R^3 + (K*s)*R^2 := by
      apply add_le_add (u.trans ?_) ?_
      · have d : s^2 ≤ s := by nlinarith
        gcongr
      · have e := a.jet_le x o
        gcongr
    _ = _ := by unfold localCost; ring
end Herman
end
end ANNS.ChapterIII.Dynamics
