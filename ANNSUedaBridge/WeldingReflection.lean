module

public import ANNSUedaBridge.WeldingMirror

/-! # ANNS III.3.11. Schwarz reflection with one-sided derivatives at every boundary point. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open scoped ComplexConjugate

theorem reflected_on (h : MapsTo f rim rim) : EqOn (reflected f) f rim := by
  intro x hx
  rw [reflected,mirror_on hx,mirror_on (h hx)]

theorem reflected_within (p : Outer f) (h : MapsTo f rim rim) (hx : x ∈ rim) :
    ∀ᶠ z in 𝓝 x, z ∈ inside → DifferentiableWithinAt ℂ (reflected f) inside z := by
  have e : ContinuousWithinAt f outside x :=
    ((p x hx).self_of_nhds (rim_out hx)).continuousWithinAt
  have t : ∀ᶠ y in 𝓝 x, y ∈ outside → f y ≠ 0 :=
    eventually_nhdsWithin_iff.mp (e.eventually_ne (unit_ne (h hx)))
  have q := mirror_tendsto hx
  filter_upwards [q.eventually t,q.eventually (p x hx),isOpen_ne.mem_nhds (unit_ne hx)]
    with z w u hz hzi
  have m := mirror_mem hzi hz
  exact reflected_diff hz (u m) (w m)

/-- Schwarz reflection of a one-sided map preserving the unit circle.
No univalence is required. -/
theorem reflection (p : Outer f) (h : MapsTo f rim rim) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F rim ∧ EqOn F f outside := by
  have e := reflected_on h
  refine ⟨weld (reflected f) f,fun x hx => weld_at
    (reflected_within p h hx) (p x hx) (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun _ t => e t)),?_⟩
  intro x hx
  rcases (show 1 ≤ ‖x‖ from hx).eq_or_lt with t|t
  · exact (weld_left _ _ t.ge).trans (e t.symm)
  exact ite_eq_right t.not_ge

end Welding
end
end ANNS.ChapterIII.Dynamics
