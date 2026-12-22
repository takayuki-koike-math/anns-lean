module

public import ANNSUedaBridge.CircleBrjunoCancellation

/-! # ANNS III.3.11. The quadratic Taylor and derivative terms. -/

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


theorem Ready.second (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band (r-d)) :
    ‖secondError F H θ q z‖ ≤ wt k 112 := by
  have t : z ∈ band r := band_mono (by linarith [u.stage.pos]) hz
  apply (u.input.taylor (buffer (u.chart.maps t) u.margin) (u.increment hz)).trans
  have v := u.change.bound _ hz
  have b : 2*(‖delta F H θ q z‖/d) ≤ wt k 56 :=
    (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right v u.stage.pos.le).trans
        (u.stage.loss (by norm_num : (57:ℝ)+1 ≤ 58))) (by norm_num : (0:ℝ) ≤ 2)).trans
      (wt_double u.stage.large (by norm_num))
  have hd := u.stage.pos
  rw [show (4:ℝ)/d/d*‖delta F H θ q z‖*‖delta F H θ q z‖ =
    2*(‖delta F H θ q z‖/d)*(2*(‖delta F H θ q z‖/d)) by ring]
  apply (mul_self_le_mul_self (by positivity) b).trans
  rw [wt_mul]
  exact wt_le u.stage.large (by norm_num)

theorem Ready.cross (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band (r-d)) :
    ‖deriv (error F H θ) z * update F H θ q z‖ ≤ wt k 122 := by
  have b := (u.input.signal u.chart u.margin' u.small).cauchy u.stage.pos hz
  have h := b.trans (u.stage.loss (by norm_num : (63:ℝ)+1 ≤ 64))
  rw [norm_mul]
  apply (mul_le_mul h (u.amplitude hz) (norm_nonneg _) (wt_pos _ _).le).trans
  rw [wt_mul]
  exact wt_le u.stage.large (by norm_num)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
