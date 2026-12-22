module

public import ANNSUedaBridge.CircleBrjunoQuadratic

/-! # ANNS III.3.11. Estimate modulo the mean, and the mean from the translation number. -/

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


theorem Ready.mod_mean (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band (r-d)) :
    ‖error F (improve F H θ q) θ z -
      deriv H (z+θ) * coeff (normalized F H θ) 0‖ ≤ wt k 110 := by
  have t : z ∈ band r := band_mono (by linarith [u.stage.pos]) hz
  have g := u.stage.large
  rw [u.cancel t]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (wt_add g
    (by norm_num : (110:ℝ)+1 ≤ 111) (by norm_num : (110:ℝ)+1 ≤ 123)))
  · exact (norm_add_le _ _).trans ((add_le_add (u.second hz) (u.cross hz)).trans
      (wt_add g (by norm_num) (by norm_num)))
  · rw [norm_mul]
    exact (mul_le_mul (u.chart.upper (shifted t θ)) (u.remainder hz) (norm_nonneg _)
      (by norm_num)).trans (wt_double g (by norm_num))

/-- A point of zero defect exists for the new real chart too. It bounds
the coefficient of frequency zero without changing the translation. -/
theorem Ready.mean (u : Ready V F H θ R r A B k q d D) :
    ‖coeff (normalized F H θ) 0‖ ≤ wt k 109 := by
  obtain ⟨x,hx⟩ := u.input.vanish u.next
  have b := u.mod_mean (real_mem u.change.pos.le x)
  rw [hx,zero_sub,norm_neg,norm_mul] at b
  have l := mul_le_mul_of_nonneg_right (u.chart.lower (shifted (real_mem u.chart.pos.le x) θ))
    (norm_nonneg (coeff (normalized F H θ) 0))
  linarith only [l,b,wt_double u.stage.large (by norm_num : (109:ℝ)+1 ≤ 110)]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
