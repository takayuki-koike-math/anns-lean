module

public import ANNSUedaBridge.CircleBrjunoChart

/-! # ANNS III.3.11. Pass from the chart to a homeomorphism of the real line. -/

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


theorem Chart.axis_pos (c : Chart H r A B) (x : ℝ) :
    0 < deriv (fun x : ℝ => (H x).re) x := by
  rw [(c.axis_reg x).differentiableAt.hasDerivAt.real_of_complex.deriv]
  have t := Complex.re_le_norm (1-deriv H x)
  rw [sub_re,one_re,norm_sub_rev] at t
  linarith [c.small,c.tangent x (real_mem c.pos.le _)]

theorem Chart.unit (c : Chart H r A B) :
    ∃ V : CircleDeg1Liftˣ, ∀ x : ℝ, (((V:CircleDeg1Lift) x):ℂ) = H x := by
  have b := strictMono_of_deriv_pos c.axis_pos
  let v : CircleDeg1Lift := {
    toFun := fun x : ℝ => (H x).re
    monotone' := b.monotone
    map_add_one' := by
      intro x
      rw [ofReal_add,ofReal_one,c.periodic,add_re,one_re] }
  have hc : Continuous v := continuous_iff_continuousAt.mpr
    (fun x => (c.axis_reg x).differentiableAt.hasDerivAt.real_of_complex.continuousAt)
  have hv : IsUnit v := CircleDeg1Lift.isUnit_iff_bijective.mpr
    ⟨b.injective,v.continuous_iff_surjective.mp hc⟩
  exact ⟨hv.unit,c.real.real⟩

theorem real_match (f V : CircleDeg1Liftˣ) :
    ∃ x : ℝ, (f : CircleDeg1Lift) ((V:CircleDeg1Lift) x) =
      (V:CircleDeg1Lift) (x+(f:CircleDeg1Lift).translationNumber) := by
  let g := (↑V⁻¹ : CircleDeg1Lift) * (f:CircleDeg1Lift) * (V:CircleDeg1Lift)
  have hc : Continuous g := (CircleDeg1Lift.toOrderIso V⁻¹).continuous.comp
    ((CircleDeg1Lift.toOrderIso f).continuous.comp (CircleDeg1Lift.toOrderIso V).continuous)
  obtain ⟨x,hx⟩ := g.exists_eq_add_translationNumber hc
  have w : g.translationNumber = (f:CircleDeg1Lift).translationNumber :=
    CircleDeg1Lift.translationNumber_conj_eq' _ _
  rw [w] at hx
  refine ⟨x,?_⟩
  rw [← hx]
  exact (CircleDeg1Lift.units_apply_inv_apply V _).symm

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
