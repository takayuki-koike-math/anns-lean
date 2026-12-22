module

public import ANNSUedaBridge.CremerFormalDirection

/-! # ANNS III.3.14. The inverse series is formal only in the strong Cremer case. -/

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
theorem FormalCoordinate.inverse_diverges (w : FormalCoordinate p μ q)
    (h : q.radius = 0) :
    ∃ t : Series, t.coeff 0 = 0 ∧ t.coeff 1 = 1 ∧
      t.comp q = FormalMultilinearSeries.id ℂ ℂ 0 ∧
      q.comp t = FormalMultilinearSeries.id ℂ ℂ 0 ∧
      t.radius = 0 ∧ ∀ z : ℂ, z ≠ 0 → ¬ Summable (fun n : ℕ => t.coeff n * z^n) := by
  obtain ⟨t,u,v,e,k⟩ := w.inverse
  have l : t.radius = 0 := by
    by_contra b
    exact (inverse_of_positive w.zero v e (pos_iff_ne_zero.mpr b)).ne h.symm
  exact ⟨t,u,v,e,k,l,fun _ j => radius_zero_point l j⟩
end Schroeder
end
end ANNS.ChapterIII.Dynamics
