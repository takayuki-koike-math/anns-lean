module

public import ANNSUedaBridge.HermanTaylorTrajectory

/-! # ANNS III.3.11. Reference orbit identity and a budget for the full orbit. -/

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
theorem TaylorControl.trajectory_eq (d : TaylorControl V F r K) (o : 0 < t) (x : ℝ)
    (i : ℕ) (w : ℂ) :
    F^[i] (x+t*w) = (((V:CircleDeg1Lift)^[i] x:ℝ):ℂ) +
      (localScale V t x i:ℂ) * trajectory V F t x i w := by
  induction i with
  | zero => simp [trajectory,localScale_start]
  | succ i ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply' (V:CircleDeg1Lift),trajectory,
      comp_apply,localScale_step d.smooth]
    exact localStep_identity d _ (mul_pos o (d.smooth.velocity_pos _ _)) _

structure TaylorRoom (r K E R u d : ℝ) : Prop where
  positive : 0 < R
  cost : 0 < K
  small : 0 < u
  step : u ≤ 1
  hol : u*R < r
  safety : u*localCost K R ≤ 1
  margin : d ≤ 1
  budget : u*(R+1)^2 + u*errorCost K R*E ≤ d

theorem taylor_room (o : 0 < r) (k : 0 < K) (p : 0 < R) (l : 0 < d) (m : d ≤ 1) (E : ℝ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), TaylorRoom r K E R u d := by
  have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds zero_lt_one),
    (t.mul_const R).eventually (gt_mem_nhds (by simpa using o : (0:ℝ)*R < r)),
    (t.mul_const (localCost K R)).eventually (gt_mem_nhds
      (by simp : (0:ℝ)*localCost K R < 1)),
    ((t.mul_const ((R+1)^2)).add ((t.mul_const (errorCost K R)).mul_const E)).eventually
      (gt_mem_nhds (by simpa using l : (0:ℝ)*(R+1)^2 + 0*errorCost K R*E < d))]
      with u hu e a b c
  exact ⟨p,k,hu,le_of_lt e,a,le_of_lt b,m,le_of_lt c⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
