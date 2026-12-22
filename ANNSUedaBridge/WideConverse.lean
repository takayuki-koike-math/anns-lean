module

public import ANNSUedaBridge.WideLinearization

/-! # ANNS III.3.11. From a small perturbation to univalence on a slightly smaller strip. -/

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

variable {t ν ε : ℝ}

theorem wide_of_close (v : 0 < r) (e : (V:CircleDeg1Lift).translationNumber = θ)
    (a : DifferentiableOn ℂ F (strip (r+2))) (u : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    (b : ∀ z ∈ strip (r+2), ‖F z - (z+θ)‖ < 1/2) :
    Wide V F θ r := by
  have g : band (r+1) ⊆ strip (r+2) :=
    fun _ hz => (show _ ≤ r+1 from hz).trans_lt (by linarith)
  have p : AnalyticOnNhd ℂ F (band (r+1)) :=
    fun _ hz => a.analyticAt ((strip_open _).mem_nhds (g hz))
  have w : band r ⊆ band (r+1) := band_mono (by linarith)
  have h : Signal (motion F θ) (r+1) (1/2) := by
    refine ⟨by linarith,fun _ hz => (p _ hz).sub (analyticAt_id.add analyticAt_const),
      ?_,fun _ hz => (b _ (g hz)).le⟩
    intro z hz
    rw [motion,lift_period (by linarith : 0 ≤ r+1) p _ u _ hz,motion]
    abel
  have l (z : ℂ) (hz : z ∈ band r) : ‖deriv (motion F θ) z‖ ≤ 1/2 := by
    have t := h.cauchy zero_lt_one (by rwa [add_sub_cancel_right] : z ∈ band (r+1-1))
    simpa only [div_one] using t
  refine ⟨v,p.mono w,?_,u,e⟩
  intro z hz y hy c
  have t := (band_convex r).norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => (h.analytic _ (w hx)).differentiableAt) l hz hy
  rw [motion,motion,c,sub_sub_sub_cancel_left,add_sub_add_right_eq_sub,norm_sub_rev] at t
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-z)] : ‖y-z‖ = 0))).symm

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
