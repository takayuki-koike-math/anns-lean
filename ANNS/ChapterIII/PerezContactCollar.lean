module

public import ANNS.ChapterIII.PerezExteriorComposition

/-! # ANNS III.3.24. Open neighborhoods from an exterior coordinate. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

def ringSet (s : ℝ) := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < s}

/-- The open side of a curve of parameter radius s, including the full compactum. -/
def domain (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (s : ℝ) :=
  K ∪ h '' ringSet s

theorem open_ring (s : ℝ) : IsOpen (ringSet s) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem ring_mono (l : r ≤ s) : ringSet r ⊆ ringSet s :=
  fun _ j => ⟨j.1,j.2.trans_le l⟩

theorem domain_mono (l : r ≤ s) : domain K h r ⊆ domain K h s :=
  union_subset_union_right _ (image_mono (ring_mono l))

/-- A coordinate is only required on the open annulus. In particular it
need not extend continuously to the boundary of the compactum. -/
structure Param (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (R : ℝ) : Prop where
  radius : 1 < R
  source : ringSet R ⊆ h.source
  avoids : ∀ z ∈ ringSet R, h z ∉ K
  inside : ∀ r : ℝ, 1 < r → K ⊆ interior (domain K h r)

theorem Param.open_domain (a : Param K h R) (l : 1 < s) (m : s ≤ R) :
    IsOpen (domain K h s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x (hx|hx)
  · exact mem_interior_iff_mem_nhds.mp (a.inside s l hx)
  have op := h.isOpen_image_of_subset_source (open_ring s) ((ring_mono m).trans a.source)
  exact mem_of_superset (op.mem_nhds hx) subset_union_right

theorem Param.outside (a : Param K h R) (hx : x ∈ domain K h R) (b : x ∉ K) :
    x ∈ h.target ∧ h.symm x ∈ ringSet R := by
  obtain ⟨z,hz,rfl⟩ := hx.resolve_left b
  exact ⟨h.map_source (a.source hz),by rwa [h.left_inv (a.source hz)]⟩

theorem exterior_param (hh : Exterior K h) (ck : IsCompact K) (l : 1 < R) :
    Param K h R := by
  refine ⟨l,fun _ hz => hh.source_iff.mpr hz.1,fun _ hz => hh.avoids hz.1,?_⟩
  intro r hr
  obtain ⟨δ,hδ,hd⟩ := thin_collar (h := h.symm) ck hh.target hh.source hh.infinity
    isOpen_ball (closedBall_subset_ball hr)
  apply Subset.trans (self_subset_thickening hδ K)
  apply interior_maximal _ isOpen_thickening
  intro z hz
  by_cases hK : z ∈ K
  · exact Or.inl hK
  refine Or.inr ⟨h.symm z,⟨hh.inverse_outside hK,?_⟩,h.right_inv (by rwa [hh.target])⟩
  exact mem_ball_zero_iff.mp (hd z hz hK)

theorem exterior_domains (hh : Exterior K h) (ho : IsOpen U) (inc : K ⊆ U) :
    ∃ r : ℝ, 1 < r ∧ domain K h r ⊆ U := by
  obtain ⟨r,hr,t⟩ := hh.outer_collar ho inc
  exact ⟨r,hr,union_subset inc (image_subset_iff.mpr (fun z hz => t z hz.1 hz.2))⟩

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
