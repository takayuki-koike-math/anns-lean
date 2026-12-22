module

public import ANNSUedaBridge.SingularBaire
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # ANNS III.3.11. The inverse analytic map and the obstruction in both normalized coordinates. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SingularAngle
open CircleDeg1Lift
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

theorem inverse_analytic (t : ℝ) :
    AnalyticOnNhd ℝ (↑(diffeo t)⁻¹ : CircleDeg1Lift) univ := by
  let G := diffeo t
  let f := (G : CircleDeg1Lift)
  let g := (↑G⁻¹ : CircleDeg1Lift)
  intro x _
  have h : AnalyticAt ℝ (g ∘ f) (g x) := by
    rw [show (g:ℝ → ℝ) ∘ f = id from funext (units_inv_apply_apply G)]
    exact analyticAt_id
  have e : f (g x) = x := units_apply_inv_apply G x
  have p : deriv f (g x) ≠ 0 := (wave_positive t (g x)).ne'
  have v := (analyticAt_comp_iff_of_deriv_ne_zero (analytic t _ (mem_univ (g x))) p).mp h
  change AnalyticAt ℝ g (f (g x)) at v
  rwa [e] at v

theorem both {V : CircleDeg1Liftˣ} (h : Singular V) (h₀ : (V:CircleDeg1Lift) 0 = 0) :
    ¬ AbsolutelyContinuousOnInterval (V:CircleDeg1Lift) 0 1 ∧
    ¬ AbsolutelyContinuousOnInterval (↑V⁻¹:CircleDeg1Lift) 0 1 := by
  have k : (V:CircleDeg1Lift) 1 = 1 := by
    simpa only [h₀,zero_add] using (V:CircleDeg1Lift).map_add_one 0
  have e := h.inverse_not_ac (F:=↑V⁻¹) (units_inv_apply_apply V)
  rw [h₀,k] at e
  exact ⟨h.not_ac,e⟩

/-- The input here is discharged by III.3.2 on the actual sine family in
the circle-level application. The angle can lie in any requested interval. -/
theorem select (hc : Continuous angle) (hab : a < b) :
    ∃ t, angle t ∈ Ioo a b ∧ Irrational (angle t) ∧ ∀ H, Factor t H → Singular H := by
  obtain ⟨x,hx,e⟩ := (exceptional_dense hc).exists_between hab
  obtain ⟨t,ht⟩ := onto hc x
  refine ⟨t,ht.symm ▸ e,?_,hx.2 t ht⟩
  rw [ht]
  exact hx.1

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
