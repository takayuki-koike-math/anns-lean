module

public import ANNSUedaBridge.CremerFormalZero

/-! # ANNS III.3.14. The formal solution, uniqueness and its divergence on every positive disk. -/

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
namespace Schroeder
open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension
open scoped ENNReal
variable {θ A r : ℝ} {d j n : ℕ} {μ : ℂ} {p q t : Series} {b : ℕ → ℂ}
  {f g h : ℂ → ℂ} {P : Polynomial ℂ} {H : Germ}
theorem cremer_formal (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ) (v : HasFPowerSeriesAt (value P) p 0) :
    ∃ q : Series, FormalCoordinate p μ q ∧
      (∀ t, FormalCoordinate p μ t → t = q) ∧ q.radius = 0 ∧
      ∀ r > 0, ¬ Summable (fun n : ℕ => ‖coefficients p.coeff μ n‖ * r^n) := by
  have j : deriv (value P) 0 = μ := (P.hasDerivAt 0).deriv.trans a.tangent
  have z := (exponent v).1.trans a.fixed
  have e := (exponent v).2.trans j
  have i := nonresonant_of_unit u b
  obtain ⟨q,w,g⟩ := formal_coordinate_unique i z e
  have h := w.cremer_zero a u b l c v
  exact ⟨q,w,g,h,fun _ t => w.not_summable h i z e t⟩
end Schroeder
end
end ANNS.ChapterIII.Dynamics
