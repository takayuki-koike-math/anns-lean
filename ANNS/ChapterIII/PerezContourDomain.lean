module

public import ANNS.ChapterIII.PerezContourRetraction

/-! # ANNS v1.2, III.3.27. The domain inside a level, and its continuous retraction -/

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

/-- The filled region includes the outer level. -/
def region (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (s : ℝ) : Set ℂ :=
  K ∪ h '' {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ ≤ s}

/-- The strict sublevel includes the whole compactum. -/
def inside (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (s : ℝ) : Set ℂ :=
  K ∪ h '' {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < s}

theorem retract_maps (hh : Exterior K h) (hs : 1 < s) (x : ℂ) :
    retract K h s x ∈ region K h s := by
  by_cases hx : x ∈ K
  · rw [retract_on h s hx]
    exact Or.inl hx
  have hz := hh.inverse_outside hx
  rw [retract,ite_eq_right hx]
  exact Or.inr ⟨capRadius s (h.symm x),⟨cap_outside hs hz,
    (cap_norm hs hz).trans_le (min_le_right _ _)⟩,rfl⟩

theorem retract_continuous (hh : Exterior K h) (hk : IsCompact K) (hs : 1 < s) :
    Continuous (retract K h s) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ K
  · exact continuousAt_id.congr (retract_near hh hk hs hx).symm
  have hx' : x ∈ h.target := by rw [hh.target];exact hx
  have hz := hh.inverse_outside hx
  have ha := (h.continuousAt (hh.source_iff.mpr (cap_outside hs hz))).comp (cap_continuous s hz)
  have hc := ha.comp (h.symm.continuousAt hx')
  apply hc.congr
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with w hw
  exact (ite_eq_right hw : retract K h s w = h (capRadius s (h.symm w))).symm

theorem inside_subset (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (s : ℝ) :
    inside K h s ⊆ region K h s :=
  union_subset_union (Subset.refl _) (image_mono (fun _ hw ↦ ⟨hw.1,hw.2.le⟩))

end ANNS.ChapterIII.Dynamics.Perez.Periodic
