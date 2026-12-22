module

public import ANNSUedaBridge.CircleBrjunoTangent

/-! # ANNS III.3.11. Control of the new degree one chart. -/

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


theorem Ready.next (u : Ready V F H θ R r A B k q d D) :
    Chart (improve F H θ q) (r-4*d) (A+d) (B+D) := by
  have h : band (r-4*d) ⊆ band (r-d) := band_mono (by linarith [u.stage.pos])
  have t : band (r-4*d) ⊆ band r := band_mono (by linarith [u.stage.pos])
  refine ⟨sub_pos.mpr u.room,?_,?_,?_,?_,?_,u.slope⟩
  · intro z hz
    exact (u.chart.analytic z (t hz)).add (u.change.analytic _ (h hz))
  · intro x
    rw [improve,map_add,u.chart.real,delta,map_mul,u.chart.axis_deriv,update,
      u.quotient.2.correct θ q x]
  · intro z
    rw [improve,u.chart.periodic,delta,u.chart.dperiod,update,correction_period,add_right_comm]
    rfl
  · intro z hz
    rw [improve,add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (u.chart.near _ (t hz)) (u.increment (h hz)).le)
  · intro z hz
    have v : deriv (improve F H θ q) z = deriv H z + deriv (delta F H θ q) z :=
      ((u.chart.analytic z (t hz)).differentiableAt.hasDerivAt.add
        (u.change.analytic _ (h hz)).differentiableAt.hasDerivAt).deriv
    rw [v,add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (u.chart.tangent _ (t hz)) (u.tangent hz))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
