module

public import ANNSUedaBridge.CircleBrjunoQuotient

/-! # ANNS III.3.11. A uniform second order estimate via two applications of Schwarz. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}


theorem slope_bound (h : AnalyticOnNhd ℂ G (ball w d))
    (b : ∀ z ∈ ball w d, ‖G z‖ ≤ M) (hz : z ∈ ball w d) :
    ‖dslope G w z‖ ≤ 2*M/d := by
  have u : MapsTo G (ball w d) (closedBall (G w) (2*M)) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (b x hx)
      (b w (mem_ball_self ((dist_nonneg (x := z)).trans_lt (mem_ball.mp hz)))))
  exact norm_dslope_le_div_of_mapsTo_ball h.differentiableOn u hz

theorem second (h : AnalyticOnNhd ℂ G (ball w d))
    (b : ∀ z ∈ ball w d, ‖G z‖ ≤ 1) (hz : ‖z‖ < d) :
    ‖G (w+z) - G w - deriv G w * z‖ ≤ 4/d/d*‖z‖*‖z‖ := by
  have t := slope_bound (show AnalyticOnNhd ℂ (dslope G w) (ball w d)
    from fun y hy => (h _ hy).dslope w) (fun _ hy => slope_bound h b hy)
      (show w+z ∈ ball w d by simpa [mem_ball,dist_eq_norm] using hz)
  rw [show 2*(2*1/d)/d = 4/d/d by ring] at t
  have s := sub_smul_dslope G w (w+z)
  have u := sub_smul_dslope (dslope G w) w (w+z)
  rw [smul_eq_mul,add_sub_cancel_left] at s
  rw [smul_eq_mul,add_sub_cancel_left,dslope_same] at u
  rw [show G (w+z) - G w - deriv G w*z = dslope (dslope G w) w (w+z)*z*z by
    rw [← s,mul_comm (dslope (dslope G w) w (w+z)) z,u]; ring,norm_mul,norm_mul]
  gcongr

theorem Data.taylor (h : Data V F θ R) (t : closedBall w d ⊆ band R) (hz : ‖z‖ < d) :
    ‖F (w+z) - F w - deriv F w * z‖ ≤ 4/d/d*‖z‖*‖z‖ := by
  let G := fun u : ℂ => F u - (u+θ)
  have a : AnalyticOnNhd ℂ G (ball w d) := fun u hu =>
    (h.hol _ (t (ball_subset_closedBall hu))).sub (analyticAt_id.add analyticAt_const)
  have b := second a (fun _ hu => h.small _ (t (ball_subset_closedBall hu))) hz
  have j : deriv G w = deriv F w - 1 :=
    ((h.hol _ (t (mem_closedBall_self ((norm_nonneg z).trans hz.le)))).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' w).add_const (θ:ℂ))).deriv
  rw [j] at b
  convert b using 2
  dsimp [G]
  ring

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
