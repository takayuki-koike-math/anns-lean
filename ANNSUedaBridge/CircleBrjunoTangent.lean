module

public import ANNSUedaBridge.CircleBrjunoIncrement

/-! # ANNS III.3.11. The coordinate correction and its derivative. -/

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
variable {V : CircleDeg1Liftˣ} {W D : ℝ}


theorem Ready.change (u : Ready V F H θ R r A B k q d D) :
    Signal (delta F H θ q) (r-d) (wt k 58) := by
  have a : band (r-d) ⊆ band r := band_mono (by linarith [u.stage.pos])
  refine ⟨by linarith [u.room,u.stage.pos],?_,?_,?_⟩
  · intro z hz
    exact (u.chart.analytic _ (a hz)).deriv.mul (correction_hol _ _ _ _)
  · intro z _
    rw [delta,u.chart.dperiod,update,correction_period]
    rfl
  · intro z hz
    rw [delta,norm_mul]
    exact (mul_le_mul (u.chart.upper (a hz)) (u.amplitude hz) (norm_nonneg _) (by norm_num)).trans
      (wt_double u.stage.large (by norm_num))

theorem Ready.increment (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band (r-d)) :
    ‖delta F H θ q z‖ < d := by
  have h := u.change.bound _ hz
  have t := (wt_double u.stage.large (by norm_num : (1:ℝ)+1 ≤ 58)).trans (u.stage.wt_le le_rfl)
  linarith [u.stage.pos]

theorem Ready.tangent (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band (r-4*d)) :
    ‖deriv (delta F H θ q) z‖ ≤ D := by
  have t := u.change.cauchy u.stage.pos
    (show z ∈ band (r-d-d) from band_mono (by linarith [u.stage.pos]) hz)
  exact t.trans ((u.stage.loss (by norm_num : (57:ℝ)+1 ≤ 58)).trans u.derivative)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
