module

public import ANNS.ChapterIII.PerezFilledImage

/-! # ANNS III.3.24. Filling a closed subset strictly inside the domain. -/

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

/-- The connected boundary of U cannot run through a bounded complementary
component of a closed subset L of U. Otherwise the open component together
with U would make the nonempty compact closure of U open in the plane. -/
theorem Admissible.fill_inside {L : Set ℂ} (a : Admissible f U)
    (cl : IsClosed L) (j : L ⊆ U) : fill L ⊆ U := by
  have b := a.fill_subset (j.trans subset_closure)
  rintro x (hx | ⟨hx,hb⟩)
  · exact j hx
  by_contra e
  have hx' : x ∈ frontier U := by
    rw [a.isOpen.frontier_eq]
    exact ⟨b (Or.inr ⟨hx,hb⟩),e⟩
  let D := connectedComponentIn Lᶜ x
  have hd : IsOpen D := cl.isOpen_compl.connectedComponentIn
  have ht : frontier U ⊆ D := by
    obtain ⟨γ,hγ,_,eq⟩ := a.jordan
    have h : IsConnected (frontier U) := eq ▸ isConnected_range hγ
    apply h.isPreconnected.subset_connectedComponentIn hx'
    intro z hz hl
    rw [a.isOpen.frontier_eq] at hz
    exact hz.2 (j hl)
  have he : closure U = U ∪ D := by
    refine Subset.antisymm ?_ (union_subset subset_closure ?_)
    · rw [closure_eq_self_union_frontier]
      exact union_subset_union_right U ht
    intro z hz
    apply b
    refine Or.inr ⟨connectedComponentIn_subset _ _ hz,?_⟩
    rwa [← connectedComponentIn_eq hz]
  have hcl : IsClopen (closure U) :=
    ⟨isClosed_closure,he ▸ a.isOpen.union hd⟩
  exact (Set.ne_empty_iff_nonempty.mpr ⟨0,subset_closure a.zero⟩)
    ((isClopen_iff.mp hcl).resolve_right a.bounded.isCompact_closure.ne_univ)

end ANNS.ChapterIII.Dynamics.Perez
