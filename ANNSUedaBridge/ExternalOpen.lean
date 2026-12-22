module

public import ANNSUedaBridge.ExternalLinearization
public import Mathlib.Analysis.Complex.OpenMapping

/-! # ANNS III.3.11. A surjective analytic trace maps neighborhoods of the circle onto neighborhoods. -/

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
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

variable {ℓ : Circle → Circle}

theorem trace_open (e : Collar.Extends ℓ H) (p : Surjective ℓ) (z : Circle) :
    𝓝 (H z) ≤ Filter.map H (𝓝 (z:ℂ)) := by
  apply (e.hol z).eventually_constant_or_nhds_le_map_nhds.resolve_left
  intro t
  have v : AnalyticOnNhd ℂ H Welding.rim := fun x hx => e.hol (Welding.onCircle x hx)
  have w : AnalyticOnNhd ℂ (fun _ => H z) Welding.rim := fun _ _ => analyticAt_const
  have c := v.eqOn_of_preconnected_of_eventuallyEq w Welding.rim_connected.isPreconnected
    (Welding.unit_circle z) t
  have y (x : Circle) : (x:ℂ) = H z := by
    obtain ⟨u,rfl⟩ := p x
    rw [← e.agrees]
    exact c (Welding.unit_circle u)
  have u := (y 1).trans (y (-1)).symm
  norm_num at u

theorem trace_covers (e : Collar.Extends ℓ H) (p : Surjective ℓ)
    {S : Set ℂ} (s : ∀ z : Circle, S ∈ 𝓝 (z:ℂ)) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → z ∈ H '' S := by
  apply outside_local (P:=fun z => z ∈ H '' S)
  intro z
  obtain ⟨u,rfl⟩ := p z
  rw [← e.agrees]
  exact trace_open e p u (image_mem_map (s u))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
