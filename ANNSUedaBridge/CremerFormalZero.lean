module

public import ANNSUedaBridge.CremerFormalChart

/-! # ANNS III.3.14. Zero radius for the unique normalized solution, for the given polynomial. -/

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
theorem cremer_no_model (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ) : ¬ ∃ H r, RotationModel (value P) μ H r := by
  rintro ⟨_,_,m⟩
  exact no_analytic_coordinate a u b l c ⟨_,model_germ m⟩

theorem nonresonant_of_unit (u : ‖μ‖ = 1) (b : Aperiodic μ) : Nonresonant μ :=
  ⟨norm_ne_zero_iff.mp (u.trans_ne one_ne_zero),b⟩

theorem FormalCoordinate.cremer_zero (w : FormalCoordinate p μ q)
    (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ) (v : HasFPowerSeriesAt (value P) p 0) :
    q.radius = 0 := by
  by_contra e
  have j : deriv (value P) 0 = μ := (P.hasDerivAt 0).deriv.trans a.tangent
  exact no_analytic_coordinate a u b l c
    ⟨_,w.of_radius v a.fixed j (pos_iff_ne_zero.mpr e)⟩
end Schroeder
end
end ANNS.ChapterIII.Dynamics
