module

public import ANNSUedaBridge.CircleBrjunoAverage

/-! # ANNS III.3.11. The non-linear Newton step for circle diffeomorphisms. -/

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


theorem Ready.reduce (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band (r-d)) :
    ‖error F (improve F H θ q) θ z‖ ≤ wt (k*(3/2)) 64 := by
  have t : z ∈ band r := band_mono (by linarith [u.stage.pos]) hz
  have j : ‖deriv H (z+θ) * coeff (normalized F H θ) 0‖ ≤ wt k 108 := by
    rw [norm_mul]
    exact (mul_le_mul (u.chart.upper (shifted t θ)) u.mean (norm_nonneg _)
      (by norm_num)).trans (wt_double u.stage.large (by norm_num))
  rw [tolerance_step]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (u.mod_mean hz) j).trans
    (wt_add u.stage.large (by norm_num) (by norm_num)))

/-- One Newton step at a continued-fraction scale. -/
theorem Ready.step (u : Ready V F H θ R r A B k q d D) :
    ∃ K, Chart K (r-4*d) (A+d) (B+D) ∧
      (∀ z ∈ band (r-4*d), ‖error F K θ z‖ ≤ wt (k*(3/2)) 64) ∧
      ∀ z ∈ band (r-4*d), ‖K z-H z‖ ≤ d := by
  have h : band (r-4*d) ⊆ band (r-d) := band_mono (by linarith [u.stage.pos])
  refine ⟨improve F H θ q,u.next,fun _ hz => u.reduce (h hz),?_⟩
  intro z hz
  rw [improve,add_sub_cancel_left]
  exact (u.increment (h hz)).le

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
