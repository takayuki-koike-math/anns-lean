module

public import ANNS.ChapterIII.PerezFill
public import ANNS.ChapterIII.PerezHausdorff

/-! # ANNS III.3.19. Invariance of the filled limit -/

@[expose] public section
noncomputable section

open Set Function Metric

namespace ANNS.ChapterIII.Dynamics.Perez

variable {L U : Set ℂ} {f : OpenPartialHomeomorph ℂ ℂ}

/-- An open partial homeomorphism defined on the filled compactum that
maps L into L also maps the whole filling into itself. -/
theorem maps_fill (hl : IsClosed L) (hk : IsCompact (fill L))
    (hs : fill L ⊆ f.source) (hi : MapsTo f L L) : MapsTo f (fill L) (fill L) := by
  rintro x (hx | ⟨hx,hb⟩)
  · exact subset_fill (hi hx)
  let D := connectedComponentIn Lᶜ x
  have hD : x ∈ D := mem_connectedComponentIn hx
  have hdo : IsOpen D := hl.isOpen_compl.connectedComponentIn
  have hd : D ⊆ fill L := by
    intro z hz
    refine Or.inr ⟨connectedComponentIn_subset _ _ hz, ?_⟩
    rwa [← connectedComponentIn_eq hz]
  have hcl := closure_minimal hd hk.isClosed
  have hfo := f.isOpen_image_of_subset_source hdo (hd.trans hs)
  have hk' := hk.image_of_continuousOn (f.continuousOn.mono hs)
  have hc' := (hk.of_isClosed_subset isClosed_closure hcl).image_of_continuousOn
    (f.continuousOn.mono (hcl.trans hs))
  have hc : closure (f '' D) ⊆ f '' closure D :=
    closure_minimal (image_mono subset_closure) hc'.isClosed
  by_contra hn
  obtain ⟨hy,hu⟩ := outside_fill_iff.mp hn
  apply hu
  refine hk'.isBounded.subset (Subset.trans ?_ (image_mono hd))
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hfo
    ⟨f x,mem_connectedComponentIn hy,mem_image_of_mem _ hD⟩
  rintro z ⟨hz,hz'⟩
  obtain ⟨y,hy',rfl⟩ := hc hz
  by_cases hym : y ∈ D
  · exact mem_image_of_mem f hym
  have hyf : y ∈ frontier D := by rw [hdo.frontier_eq]; exact ⟨hy',hym⟩
  exact False.elim ((connectedComponentIn_subset _ _ hz') (hi (hole_boundary hl hyf)))

theorem image_fill (hl : IsClosed L) (hk : IsCompact (fill L))
    (hs : fill L ⊆ f.source) (ht : fill L ⊆ f.target)
    (hi : f '' L = L) (hj : f.symm '' L = L) : f '' fill L = fill L := by
  refine Subset.antisymm (image_subset_iff.mpr (maps_fill hl hk hs
    (image_subset_iff.mp hi.subset))) (fun z hz => ?_)
  exact ⟨f.symm z, maps_fill hl hk (f := f.symm) ht (image_subset_iff.mp hj.subset) hz,
    f.right_inv (ht hz)⟩

/-- The independent second assertion of III.3.19. No marked point of L is
assumed, nor any separation theorem or connectedness of the exterior. -/
theorem lemma_3_19_fill (hu : Admissible f U) (hl : IsCompact L) (hc : IsConnected L)
    (hs : L ⊆ closure U) (hi : f '' L = L) (hj : f.symm '' L = L) :
    IsCompact (fill L) ∧ IsConnected (fill L) ∧ Full (fill L) ∧ fill L ⊆ closure U ∧
    f '' fill L = fill L ∧ f.symm '' fill L = fill L := by
  have h := hu.fill_subset hs
  have hk := hu.bounded.isCompact_closure.of_isClosed_subset (fill_closed hl.isClosed) h
  have ha := h.trans hu.branches.source
  have hb := h.trans hu.branches.target
  exact ⟨hk,fill_connected hl.isClosed hc,fill_full hk,h,
    image_fill hl.isClosed hk ha hb hi hj,
    image_fill (f := f.symm) hl.isClosed hk hb ha hj hi⟩

end ANNS.ChapterIII.Dynamics.Perez
