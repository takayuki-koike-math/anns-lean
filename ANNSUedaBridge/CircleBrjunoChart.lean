module

public import ANNSUedaBridge.CircleBrjunoLinear
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-! # ANNS III.3.11. The approximate conjugating chart and its real lift. -/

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


theorem OnAxis.real (h : OnAxis H) (x : ℝ) : ((H x).re:ℂ) = H x :=
  conj_eq_iff_re.mp (h x)

theorem OnAxis.derivative (h : OnAxis H) (ha : ∀ x : ℝ, AnalyticAt ℂ H x) :
    OnAxis (deriv H) := by
  intro x
  have d := (ha x).differentiableAt.hasDerivAt
  have b := d.real_of_complex.ofReal_comp
  rw [show (fun y : ℝ => ((H y).re:ℂ)) = fun y : ℝ => H y from funext h.real] at b
  exact conj_eq_iff_re.mpr (b.unique d.comp_ofReal)

/-- The parameters A and B control the change and its derivative separately. -/
structure Chart (H : ℂ → ℂ) (r A B : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ H (band r)
  real : OnAxis H
  periodic : ∀ z, H (z+1) = H z + 1
  near : ∀ z ∈ band r, ‖H z-z‖ ≤ A
  tangent : ∀ z ∈ band r, ‖deriv H z-1‖ ≤ B
  small : B ≤ 1/2

theorem Chart.lower (c : Chart H r A B) (hz : z ∈ band r) :
    1/2 ≤ ‖deriv H z‖ := by
  have t := norm_le_norm_sub_add (1:ℂ) (deriv H z)
  rw [norm_sub_rev,norm_one] at t
  linarith [c.small,c.tangent z hz]

theorem Chart.nonzero (c : Chart H r A B) (hz : z ∈ band r) :
    deriv H z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (c.lower hz))

theorem Chart.upper (c : Chart H r A B) (hz : z ∈ band r) :
    ‖deriv H z‖ ≤ 2 := by
  have t := norm_le_norm_sub_add (deriv H z) (1:ℂ)
  rw [norm_one] at t
  linarith [c.small,c.tangent z hz]

theorem Chart.dperiod (c : Chart H r A B) (z : ℂ) :
    deriv H (z+1) = deriv H z := by
  rw [← deriv_comp_add_const,show (fun z : ℂ => H (z+1)) = fun z => H z+1 from funext c.periodic,
    deriv_add_const]

theorem Chart.axis_reg (c : Chart H r A B) (x : ℝ) : AnalyticAt ℂ H x :=
  c.analytic _ (real_mem c.pos.le x)

theorem Chart.axis_deriv (c : Chart H r A B) : OnAxis (deriv H) :=
  c.real.derivative c.axis_reg

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
