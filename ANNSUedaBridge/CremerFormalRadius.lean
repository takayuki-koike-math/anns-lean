module

public import ANNSUedaBridge.CremerFormalSeries

/-! # ANNS III.3.14. A positive formal radius gives an analytic linearizer and conversely. -/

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
theorem FormalCoordinate.of_radius (a : FormalCoordinate p μ q)
    (u : HasFPowerSeriesAt f p 0) (z : f 0 = 0) (e : deriv f 0 = μ)
    (b : 0 < q.radius) : Linearizing f μ q.sum := by
  have v := (q.hasFPowerSeriesOnBall b).hasFPowerSeriesAt
  exact (analytic_iff u z e v).mpr (a.recurrence ((exponent u).1.trans z)
    ((exponent u).2.trans e))

theorem FormalCoordinate.radius_iff (a : FormalCoordinate p μ q) (j : Nonresonant μ)
    (u : HasFPowerSeriesAt f p 0) (z : f 0 = 0) (e : deriv f 0 = μ) :
    0 < q.radius ↔ ∃ h, Linearizing f μ h := by
  refine ⟨fun b => ⟨_,a.of_radius u z e b⟩,?_⟩
  rintro ⟨h,b⟩
  obtain ⟨s,v⟩ := b.analytic
  have t := Recursion.unique j (a.recurrence ((exponent u).1.trans z)
    ((exponent u).2.trans e)) ((analytic_iff u z e v).mp b)
  have k : q = s := coefficient_ext fun n => congrFun t n
  rw [k]
  exact v.radius_pos
end Schroeder
end
end ANNS.ChapterIII.Dynamics
