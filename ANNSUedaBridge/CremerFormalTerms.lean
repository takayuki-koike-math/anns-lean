module

public import ANNSUedaBridge.CremerFormalData

/-! # ANNS III.3.14. At every nonzero point the terms themselves fail to tend to zero. -/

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
theorem radius_zero_terms (l : q.radius = 0) {w : ℂ} (b : w ≠ 0) :
    ¬ Tendsto (fun n : ℕ => q.coeff n * w^n) atTop (𝓝 0) := by
  intro h
  have t := h.norm
  simp only [norm_zero,norm_mul,norm_pow] at t
  have k : expansion q.coeff = q := coefficient_ext fun n =>
    congrFun (expansion_coeff _) n
  have u := (expansion q.coeff).le_radius_of_tendsto (r:=‖w‖₊) (l:=0) (by
    simp only [expansion,FormalMultilinearSeries.ofScalars_norm]
    exact t)
  rw [k,l] at u
  exact (not_lt_of_ge u) (by simpa using b)

theorem radius_zero_point (l : q.radius = 0) {w : ℂ} (b : w ≠ 0) :
    ¬ Summable (fun n : ℕ => q.coeff n * w^n) :=
  fun h => radius_zero_terms l b h.tendsto_atTop_zero
end Schroeder
end
end ANNS.ChapterIII.Dynamics
