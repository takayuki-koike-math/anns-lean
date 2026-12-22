module

public import ANNSUedaBridge.CircleBrjunoWeight

/-! # ANNS III.3.11. Finite Fourier solution for the normalized error. -/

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


/-- The independent derivative allowance D defaults to the loss of strip width. -/
structure Ready (V : CircleDeg1Liftˣ) (F H : ℂ → ℂ) (θ R r A B k q d : ℝ) (D : ℝ := d) : Prop where
  input : Data V F θ R
  chart : Chart H r A B
  stage : Stage θ k q d
  margin : r+A+d ≤ R
  room : 4*d < r
  slope : B+D ≤ 1/2
  derivative : wt k 57 ≤ D
  small : ∀ z ∈ band r, ‖error F H θ z‖ ≤ wt k 64

def update (F H : ℂ → ℂ) (θ q : ℝ) := correction (normalized F H θ) θ q
def delta (F H : ℂ → ℂ) (θ q : ℝ) (z : ℂ) := deriv H z * update F H θ q z
def improve (F H : ℂ → ℂ) (θ q : ℝ) (z : ℂ) := H z + delta F H θ q z

theorem Ready.margin' (u : Ready V F H θ R r A B k q d D) : r + A ≤ R :=
  by linarith [u.margin,u.stage.pos]

theorem Ready.quotient (u : Ready V F H θ R r A B k q d D) :
    Signal (normalized F H θ) r (2 * wt k 64) ∧ OnAxis (normalized F H θ) :=
  u.input.normalize u.chart u.margin' u.small

theorem Ready.amplitude (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band (r-d)) :
    ‖update F H θ q z‖ ≤ wt k 59 := by
  apply (u.stage.amplitude u.quotient.1 hz).trans
  rw [mul_assoc,show Real.exp (4*k) = wt k (-4) by simp [wt],wt_mul]
  exact wt_double u.stage.large (by norm_num)

theorem Ready.remainder (u : Ready V F H θ R r A B k q d D) (hz : z ∈ band (r-d)) :
    ‖normalized F H θ z - (update F H θ q (z+θ) - update F H θ q z) -
        coeff (normalized F H θ) 0‖ ≤ wt k 124 := by
  let g := normalized F H θ
  change ‖g z - (correction g θ q (z+θ) - correction g θ q z) - coeff g 0‖ ≤ _
  rw [u.stage.solve,show g z - (truncate g q z - coeff g 0) - coeff g 0 = g z - truncate g q z by abel]
  apply (u.stage.tail u.quotient.1 hz).trans
  rw [mul_assoc,show Real.exp (-61*k) = wt k 61 by rfl,wt_mul]
  exact wt_double u.stage.large (by norm_num)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
