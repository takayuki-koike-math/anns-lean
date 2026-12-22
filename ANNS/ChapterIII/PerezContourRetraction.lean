module

public import ANNS.ChapterIII.PerezContourProjection

/-! # ANNS v1.2, III.3.27. Collapse the outside of the contour without any trace of h on the unit circle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {s : ℝ} {x : ℂ}

/-- The map is the identity near K and on every level up to s. -/
def retract (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (s : ℝ) (x : ℂ) : ℂ :=
  if x ∈ K then x else h (capRadius s (h.symm x))

theorem retract_on (h : OpenPartialHomeomorph ℂ ℂ) (s : ℝ) (hx : x ∈ K) :
    retract K h s x = x := ite_eq_left hx

theorem retract_levels (hh : Exterior K h) {z : ℂ} (hz : 1 < ‖z‖) (hs : ‖z‖ ≤ s) :
    retract K h s (h z) = h z := by
  rw [retract,ite_eq_right (hh.avoids hz),h.left_inv (hh.source_iff.mpr hz),cap_eq hz hs]

theorem near_K (hh : Exterior K h) (hk : IsCompact K) (hs : 1 < s) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ ∀ w ∈ V, w ∉ K → ‖h.symm w‖ < s := by
  obtain ⟨δ,hδ,ht⟩ := thin_collar (h := h.symm) hk hh.target hh.source hh.infinity isOpen_ball
    (closedBall_subset_ball (x := (0:ℂ)) hs)
  refine ⟨thickening δ K,isOpen_thickening,self_subset_thickening hδ _,fun w hw hw' ↦ ?_⟩
  simpa only [mem_ball,dist_zero_right] using ht w hw hw'

theorem retract_near (hh : Exterior K h) (hk : IsCompact K) (hs : 1 < s) (hx : x ∈ K) :
    retract K h s =ᶠ[𝓝 x] id := by
  obtain ⟨V,ho,hsu,hv⟩ := near_K hh hk hs
  filter_upwards [ho.mem_nhds (hsu hx)] with w hw
  by_cases e : w ∈ K
  · exact retract_on h s e
  rw [retract,ite_eq_right e,cap_eq (hh.inverse_outside e) (hv w hw e).le]
  exact h.right_inv (by rw [hh.target];exact e)

end ANNS.ChapterIII.Dynamics.Perez.Periodic
