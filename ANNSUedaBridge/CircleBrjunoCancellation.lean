module

public import ANNSUedaBridge.CircleBrjunoNewChart

/-! # ANNS III.3.11. Cancellation of the linear part of the defect. -/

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


theorem Ready.chain (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band r) :
    deriv (error F H θ) z = deriv F (H z) * deriv H z - deriv H (z+θ) := by
  have a := (u.input.hol _ (u.chart.source u.margin' hz)).differentiableAt.hasDerivAt
  have b := (u.chart.analytic _ (shifted hz θ)).differentiableAt.hasDerivAt
  have t := (a.comp z (u.chart.analytic z hz).differentiableAt.hasDerivAt).sub
    (b.comp z ((hasDerivAt_id' z).add_const (θ:ℂ)))
  rw [mul_one] at t
  exact t.deriv

def secondError (F H : ℂ → ℂ) (θ q : ℝ) (z : ℂ) :=
  F (improve F H θ q z) - F (H z) - deriv F (H z) * delta F H θ q z

theorem Ready.cancel (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band r) (w : ℂ) :
    error F (improve F H θ q) θ z - deriv H (z+θ) * w =
      secondError F H θ q z + deriv (error F H θ) z * update F H θ q z +
        deriv H (z+θ) * (normalized F H θ z - (update F H θ q (z+θ) - update F H θ q z) - w) := by
  have v : deriv H (z+θ) * normalized F H θ z = error F H θ z :=
    mul_div_cancel₀ _ (u.chart.nonzero (shifted hz θ))
  rw [u.chain hz,mul_sub (deriv H (z+θ)),mul_sub (deriv H (z+θ)),v]
  unfold secondError error improve delta
  ring

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
