module

public import ANNSUedaBridge.CircleBrjunoIdentity

/-! # ANNS III.3.11. Univalence and real analytic inverse of the conjugating chart. -/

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
variable {K : ℕ → ℂ → ℂ}

theorem Chart.univalent (c : Chart H r A B) : InjOn H (band r) := by
  let g := fun z => H z - z
  have b (x : ℂ) (hx : x ∈ band r) : ‖deriv g x‖ ≤ B := by
    have j : deriv g x = deriv H x - 1 :=
      ((c.analytic _ hx).differentiableAt.hasDerivAt.sub (hasDerivAt_id' x)).deriv
    rw [j]
    exact c.tangent x hx
  intro x hx y hy e
  have t := (band_convex r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (c.analytic _ hz).differentiableAt.sub (hasDerivAt_id' z).differentiableAt) b hx hy
  dsimp [g] at t
  rw [e,sub_sub_sub_cancel_left,norm_sub_rev] at t
  apply (sub_eq_zero.mp (norm_eq_zero.mp ?_)).symm
  linarith [mul_le_mul_of_nonneg_right c.small (norm_nonneg (y-x)),norm_nonneg (y-x)]

theorem Chart.real_unit (c : Chart H r A B) :
    ∃ L : CircleDeg1Liftˣ, (∀ x : ℝ, (((L:CircleDeg1Lift) x):ℂ) = H x) ∧
      AnalyticOnNhd ℝ (L:CircleDeg1Lift) univ ∧
      AnalyticOnNhd ℝ (↑L⁻¹:CircleDeg1Lift) univ := by
  obtain ⟨L,j⟩ := c.unit
  let f := (L:CircleDeg1Lift)
  let g := (↑L⁻¹:CircleDeg1Lift)
  have v : (f : ℝ → ℝ) = fun x : ℝ => (H x).re := funext fun x => by
    rw [← j,ofReal_re]
  have p : AnalyticOnNhd ℝ f univ := by
    rw [v]
    exact fun x _ => (c.axis_reg x).re_ofReal
  refine ⟨L,j,p,?_⟩
  intro x _
  have h : AnalyticAt ℝ (g ∘ f) (g x) := by
    rw [show (g:ℝ → ℝ) ∘ f = id from funext (CircleDeg1Lift.units_inv_apply_apply L)]
    exact analyticAt_id
  have e : f (g x) = x := CircleDeg1Lift.units_apply_inv_apply L x
  have q : deriv f (g x) ≠ 0 := by rw [v]; exact (c.axis_pos _).ne'
  have t := (analyticAt_comp_iff_of_deriv_ne_zero (p _ (mem_univ (g x))) q).mp h
  change AnalyticAt ℝ g (f (g x)) at t
  rwa [e] at t

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
