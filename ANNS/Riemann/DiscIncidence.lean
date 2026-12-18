module

public import ANNS.Riemann.DiscPieces

/-!
# Incidence of faces along connected boundary arcs

For a finite family of pairwise disjoint regular open sets whose closures cover,
each frontier point belongs to the frontier of another member. Away from points
of triple incidence, the other member is constant on any connected boundary arc.
The abstract statements require no separation or manifold assumptions.
-/

@[expose] public section

open Set

namespace ANNS.Riemann

/-- A finite family of disjoint regular open faces covering the space by their closures. -/
structure RegularOpenCover {X : Type*} [TopologicalSpace X] (U : Set (Set X)) : Prop where
  finite : U.Finite
  isOpen : ∀ V ∈ U, IsOpen V
  disjoint : U.Pairwise Disjoint
  cover : (⋃ V ∈ U, closure V) = univ
  regular : ∀ V ∈ U, interior (closure V) = V

namespace RegularOpenCover

variable {X : Type*} [TopologicalSpace X] {U : Set (Set X)} (h : RegularOpenCover U)
    {V W L : Set X} {x : X}
include h

/-- Two different faces meet in their closures exactly where both frontiers meet. -/
theorem closure_inter_closure (hV : V ∈ U) (hW : W ∈ U) (hne : V ≠ W) :
    closure V ∩ closure W = frontier V ∩ frontier W := by
  have hd := h.disjoint hV hW hne
  refine Subset.antisymm ?_ (inter_subset_inter frontier_subset_closure frontier_subset_closure)
  rw [(h.isOpen V hV).frontier_eq, (h.isOpen W hW).frontier_eq]
  rintro y ⟨hyV, hyW⟩
  exact ⟨⟨hyV, disjoint_left.mp (hd.symm.closure_left (h.isOpen V hV)) hyW⟩,
    ⟨hyW, disjoint_left.mp (hd.closure_left (h.isOpen W hW)) hyV⟩⟩

/-- A point belonging to no other closed face has a whole neighbourhood in the
given closed face. Regular openness then puts the point in its interior. -/
theorem exists_partner (hV : V ∈ U) (hx : x ∈ frontier V) :
    ∃ W ∈ U, W ≠ V ∧ x ∈ frontier W := by
  let T := ⋃ W ∈ U \ {V}, closure W
  have hT : IsClosed T := h.finite.sdiff.isClosed_biUnion fun _ _ => isClosed_closure
  have hsub : Tᶜ ⊆ closure V := by
    intro y hy
    obtain ⟨W, hW, hyW⟩ := mem_iUnion₂.mp (show y ∈ ⋃ W ∈ U, closure W by
      rw [h.cover]
      exact mem_univ _)
    by_cases he : W = V
    · exact he ▸ hyW
    · exact False.elim (hy (mem_iUnion₂.mpr ⟨W, ⟨hW, he⟩, hyW⟩))
  have hxT : x ∈ T := by
    by_contra hn
    have hi := interior_maximal hsub hT.isOpen_compl
    rw [h.regular V hV] at hi
    rw [(h.isOpen V hV).frontier_eq] at hx
    exact hx.2 (hi hn)
  obtain ⟨W, ⟨hW, hne⟩, hxW⟩ := mem_iUnion₂.mp hxT
  have hm : x ∈ closure W ∩ closure V := ⟨hxW, frontier_subset_closure hx⟩
  rw [h.closure_inter_closure hW hV hne] at hm
  exact ⟨W, hW, hne, hm.1⟩

/-- On a connected arc avoiding triple incidence, the same face is opposite
the given face at every point. No closedness assumption on the arc is needed. -/
theorem existsUnique_partner (hV : V ∈ U) (hL : IsPreconnected L) (hne : L.Nonempty)
    (hsub : L ⊆ frontier V)
    (hno : ∀ x ∈ L, ∀ W ∈ U, W ≠ V → x ∈ frontier W →
      ∀ Z ∈ U, Z ≠ V → x ∈ frontier Z → W = Z) :
    ∃! W, W ∈ U ∧ W ≠ V ∧ L ⊆ frontier W := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨W, hW, hWV, hxW⟩ := h.exists_partner hV (hsub hx)
  refine ⟨W, ⟨hW, hWV, ?_⟩, ?_⟩
  · let T := ⋃ Z ∈ (U \ {V}) \ {W}, frontier Z
    have hT : IsClosed T := h.finite.sdiff.sdiff.isClosed_biUnion fun _ _ => isClosed_frontier
    have hcov : L ⊆ frontier W ∪ T := by
      intro y hy
      obtain ⟨Z, hZ, hZV, hyZ⟩ := h.exists_partner hV (hsub hy)
      by_cases he : Z = W
      · exact Or.inl (he ▸ hyZ)
      · exact Or.inr (mem_iUnion₂.mpr ⟨Z, ⟨⟨hZ, hZV⟩, he⟩, hyZ⟩)
    intro y hy
    by_contra hn
    obtain ⟨z, hz, hzW, hzT⟩ := isPreconnected_closed_iff.mp hL _ _
      isClosed_frontier hT hcov ⟨x, hx, hxW⟩ ⟨y, hy, (hcov hy).resolve_left hn⟩
    obtain ⟨Z, ⟨⟨hZ, hZV⟩, hZW⟩, hzZ⟩ := mem_iUnion₂.mp hzT
    exact hZW (hno z hz Z hZ hZV hzZ W hW hWV hzW)
  · rintro Z ⟨hZ, hZV, hLZ⟩
    exact hno x hx Z hZ hZV (hLZ hx) W hW hWV hxW

/-- Shared incidence extends to the endpoints, where additional faces may meet. -/
theorem existsUnique_partner_closure (hV : V ∈ U) (hL : IsPreconnected L) (hne : L.Nonempty)
    (hsub : L ⊆ frontier V)
    (hno : ∀ x ∈ L, ∀ W ∈ U, W ≠ V → x ∈ frontier W →
      ∀ Z ∈ U, Z ≠ V → x ∈ frontier Z → W = Z) :
    ∃! W, W ∈ U ∧ W ≠ V ∧ closure L ⊆ frontier V ∩ frontier W := by
  obtain ⟨W, ⟨hW, hWV, hLW⟩, hu⟩ := h.existsUnique_partner hV hL hne hsub hno
  refine ⟨W, ⟨hW, hWV, closure_minimal (subset_inter hsub hLW)
    (isClosed_frontier.inter isClosed_frontier)⟩, ?_⟩
  rintro Z ⟨hZ, hZV, hLZ⟩
  exact hu Z ⟨hZ, hZV, fun _ hy => (hLZ (subset_closure hy)).2⟩

end RegularOpenCover

/-- The closed panels supply the required cover for the open coordinate pieces. -/
theorem DiscAtlas.regularOpenCover_piece {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [T2Space Y] (A : DiscAtlas Y) {s : Fin A.size → ℝ} (hs : A.Admissible s) :
    RegularOpenCover (range (A.piece s)) where
  finite := finite_range _
  isOpen := by
    rintro _ ⟨i, rfl⟩
    exact A.isOpen_piece hs i
  disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact A.disjoint_piece s (fun e => hne (congrArg _ e))
  cover := by
    rw [biUnion_range]
    exact A.iUnion_panel hs
  regular := by
    rintro _ ⟨i, rfl⟩
    exact A.interior_panel hs i

end ANNS.Riemann
