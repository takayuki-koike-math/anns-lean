module

public import ANNSUedaBridge.CremerFormalRadius

/-! # ANNS III.3.14. Formal invertibility is independent of the radius. -/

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
theorem FormalCoordinate.inverse (a : FormalCoordinate p μ q) :
    ∃ t : Series, t.coeff 0 = 0 ∧ t.coeff 1 = 1 ∧
      t.comp q = FormalMultilinearSeries.id ℂ ℂ 0 ∧
      q.comp t = FormalMultilinearSeries.id ℂ ℂ 0 :=
  inverse_exists a.zero a.one

theorem FormalCoordinate.not_summable (a : FormalCoordinate p μ q)
    (l : q.radius = 0) (j : Nonresonant μ) (z : p.coeff 0 = 0) (e : p.coeff 1 = μ)
    (b : 0 < r) :
    ¬ Summable (fun n : ℕ => ‖coefficients p.coeff μ n‖ * r^n) := by
  intro t
  have h := Converges.radius (b:=coefficients p.coeff μ) ⟨r,b,t⟩
  have u : expansion (coefficients p.coeff μ) = q :=
    coefficient_ext fun n => congrFun ((expansion_coeff _).trans
      (a.coefficients_eq j z e).symm) n
  rw [u,l] at h
  exact (lt_irrefl _ h)
end Schroeder
end
end ANNS.ChapterIII.Dynamics
