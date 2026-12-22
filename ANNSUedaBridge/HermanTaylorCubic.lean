module

public import ANNSUedaBridge.HermanTaylorDiagonal

/-! # ANNS III.3.11. Cubic error on a disk via three Schwarz estimates. -/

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
theorem third_remainder (p : AnalyticAt ℂ F w) (h : ℂ) :
    F (w+h) - F w - deriv F w * h - deriv (deriv F) w / 2 * h^2 =
      dslope (dslope (dslope F w) w) w (w+h) * h^3 := by
  have a := sub_smul_dslope F w (w+h)
  have b := sub_smul_dslope (dslope F w) w (w+h)
  have c := sub_smul_dslope (dslope (dslope F w) w) w (w+h)
  rw [smul_eq_mul,add_sub_cancel_left] at a
  rw [smul_eq_mul,add_sub_cancel_left,dslope_same] at b
  rw [smul_eq_mul,add_sub_cancel_left,dslope_same,slope_twice p] at c
  linear_combination -a - h*b - h^2*c

theorem third_bound (p : AnalyticOnNhd ℂ F (ball w r)) (u : MapsTo F (ball w r)
    (closedBall (F w) M)) (l : ‖h‖ < r) :
    ‖F (w+h) - F w - deriv F w * h - deriv (deriv F) w / 2 * h^2‖ ≤
      2*(2*(M/r)/r)/r * ‖h‖^3 := by
  have a : ∀ z ∈ ball w r, ‖dslope F w z‖ ≤ M/r :=
    fun _ k => norm_dslope_le_div_of_mapsTo_ball p.differentiableOn u k
  have b : AnalyticOnNhd ℂ (dslope F w) (ball w r) := fun _ k => (p _ k).dslope w
  have j := slope_bound (show AnalyticOnNhd ℂ (dslope (dslope F w) w) (ball w r)
    from fun _ k => (b _ k).dslope w) (fun _ k => slope_bound b a k)
    (show w+h ∈ ball w r by simpa [mem_ball,dist_eq_norm] using l)
  rw [third_remainder (p w (mem_ball_self ((norm_nonneg h).trans_lt l))),norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right j (by positivity)
end Herman
end
end ANNS.ChapterIII.Dynamics
