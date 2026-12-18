module

public import ANNS.Riemann.DiscIncidence
public import ANNS.Riemann.BoundaryPartition

/-!
# Matching the marked edges of adjacent faces

Suppose all points where three closed faces meet are marked. The unmarked
part of an edge is connected and dense in that edge. Its opposite face is
therefore constant, and the finite boundary partition of the opposite face
contains the very same edge.
-/

@[expose] public section

open Set

namespace ANNS.Riemann

variable {X : Type*} [TopologicalSpace X] {M L J V W : Set X}

namespace IsMarkedArc

variable (h : IsMarkedArc M L)
include h

theorem isCompact : IsCompact L := by
  obtain ⟨γ, hc, _, rfl, _⟩ := h
  exact isCompact_range hc

theorem isClosed [T2Space X] : IsClosed L := h.isCompact.isClosed

/-- The unmarked part of a marked arc is exactly the image of the open interval. -/
theorem param_sdiff : ∃ γ : unitInterval → X, Continuous γ ∧ Function.Injective γ ∧
    range γ = L ∧ γ '' Ioo 0 1 = L \ M := by
  obtain ⟨γ, hc, hi, rfl, hm⟩ := h
  refine ⟨γ, hc, hi, rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    exact ⟨⟨t, rfl⟩, fun ht => ((hm t).mp ht).elim h₀.ne' h₁.ne⟩
  · rintro ⟨⟨t, rfl⟩, hn⟩
    refine ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩, rfl⟩
    · exact fun e => hn ((hm t).mpr (Or.inl e))
    · exact fun e => hn ((hm t).mpr (Or.inr e))

theorem isConnected_sdiff : IsConnected (L \ M) := by
  obtain ⟨γ, hc, _, _, he⟩ := h.param_sdiff
  rw [← he]
  have h₀ : (0 : unitInterval) < 1 := (show (0 : ℝ) < 1 from zero_lt_one)
  exact (isConnected_Ioo h₀).image γ hc.continuousOn

theorem isPreconnected_sdiff : IsPreconnected (L \ M) :=
  h.isConnected_sdiff.isPreconnected

theorem sdiff_nonempty : (L \ M).Nonempty := h.isConnected_sdiff.nonempty

theorem closure_sdiff [T2Space X] : closure (L \ M) = L := by
  refine Subset.antisymm (closure_minimal sdiff_subset h.isClosed) ?_
  obtain ⟨γ, hc, _, hr, he⟩ := h.param_sdiff
  rw [← he, ← hr]
  have h₀ : (0 : unitInterval) < 1 := (show (0 : ℝ) < 1 from zero_lt_one)
  rintro _ ⟨t, rfl⟩
  apply image_closure_subset_closure_image hc
  rw [closure_Ioo h₀.ne]
  exact ⟨t, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩

end IsMarkedArc

namespace BoundaryPartition

variable {F : Set (Set X)} (b : BoundaryPartition V M F)
include b

theorem edge_subset_frontier (hL : L ∈ F) : L ⊆ frontier V := by
  rw [← b.cover]
  exact subset_sUnion_of_mem hL

/-- A connected subset of the unmarked frontier lies in whichever edge it meets. -/
theorem subset_edge_of_meet [T2Space X] {T : Set X} (ht : IsPreconnected T)
    (hsub : T ⊆ frontier V \ M) (hJ : J ∈ F) (hm : (T ∩ J).Nonempty) : T ⊆ J := by
  let R := ⋃₀ (F \ {J})
  have hr : IsClosed R :=
    b.finite.sdiff.isClosed_sUnion fun L hL => (b.arc L hL.1).isClosed
  have hcov : T ⊆ J ∪ R := by
    intro x hx
    have h := (hsub hx).1
    rw [← b.cover] at h
    obtain ⟨L, hL, hxL⟩ := h
    by_cases he : L = J
    · exact Or.inl (he ▸ hxL)
    · exact Or.inr ⟨L, ⟨hL, he⟩, hxL⟩
  intro x hx
  by_contra hn
  obtain ⟨y, hy, hyJ, L, ⟨hL, hne⟩, hyL⟩ := isPreconnected_closed_iff.mp ht J R
    (b.arc J hJ).isClosed hr hcov hm ⟨x, hx, (hcov hx).resolve_left hn⟩
  exact (hsub hy).2 (b.meet L hL J hJ hne ⟨hyL, hyJ⟩)

end BoundaryPartition

namespace RegularOpenCover

variable [T2Space X] {U : Set (Set X)} (h : RegularOpenCover U)
    (hM : ∀ V ∈ U, ∀ W ∈ U, ∀ Z ∈ U, V ≠ W → V ≠ Z → W ≠ Z →
      closure V ∩ closure W ∩ closure Z ⊆ M)
include h hM

/-- An unmarked point shared by an arc and a second face forces the entire
arc, including both marked endpoints, onto the second frontier. -/
theorem arc_subset_frontier_of_meet (hV : V ∈ U) (hW : W ∈ U) (hL : IsMarkedArc M L)
    (hsub : L ⊆ frontier V) {x : X} (hx : x ∈ L \ M) (hxW : x ∈ frontier W) :
    L ⊆ frontier W := by
  by_cases he : W = V
  · exact he.symm ▸ hsub
  have hno : ∀ y ∈ L \ M, ∀ A ∈ U, A ≠ V → y ∈ frontier A →
      ∀ Z ∈ U, Z ≠ V → y ∈ frontier Z → A = Z := by
    intro y hy A hA hAV hyA Z hZ hZV hyZ
    by_contra hne
    exact hy.2 (hM V hV A hA Z hZ hAV.symm hZV.symm hne
      ⟨⟨frontier_subset_closure (hsub hy.1), frontier_subset_closure hyA⟩,
        frontier_subset_closure hyZ⟩)
  obtain ⟨A, ⟨hA, hAV, hLA⟩, _⟩ := h.existsUnique_partner_closure hV
    hL.isPreconnected_sdiff hL.sdiff_nonempty (sdiff_subset.trans hsub) hno
  rw [hL.closure_sdiff] at hLA
  have hWA := hno x hx W hW he hxW A hA hAV (hLA hx.1).2
  rw [hWA]
  exact hLA.trans inter_subset_right

variable (B : Set X → Set (Set X)) (hb : ∀ V ∈ U, BoundaryPartition V M (B V))
include hb

theorem edge_subset_of_meet (hV : V ∈ U) (hW : W ∈ U) (hL : L ∈ B V) (hJ : J ∈ B W)
    {x : X} (hxL : x ∈ L) (hxJ : x ∈ J) (hn : x ∉ M) : L ⊆ J := by
  have ha := (hb V hV).arc L hL
  have hf := h.arc_subset_frontier_of_meet hM hV hW ha ((hb V hV).edge_subset_frontier hL)
    ⟨hxL, hn⟩ ((hb W hW).edge_subset_frontier hJ hxJ)
  have hs := (hb W hW).subset_edge_of_meet ha.isPreconnected_sdiff
    (sdiff_subset_sdiff hf (Subset.refl M)) hJ ⟨x, ⟨hxL, hn⟩, hxJ⟩
  exact ha.closure_sdiff ▸ closure_minimal hs ((hb W hW).arc J hJ).isClosed

/-- Distinct edges from the entire family of boundary partitions meet only at marks. -/
theorem edge_meet :
    ∀ L ∈ (⋃ V ∈ U, B V), ∀ J ∈ (⋃ V ∈ U, B V), L ≠ J → L ∩ J ⊆ M := by
  intro L hL J hJ hne x hx
  obtain ⟨V, hV, hLV⟩ := mem_iUnion₂.mp hL
  obtain ⟨W, hW, hJW⟩ := mem_iUnion₂.mp hJ
  by_contra hn
  exact hne (Subset.antisymm (h.edge_subset_of_meet hM B hb hV hW hLV hJW hx.1 hx.2 hn)
    (h.edge_subset_of_meet hM B hb hW hV hJW hLV hx.2 hx.1 hn))

/-- Every edge occurs in the partition of exactly one other face. -/
theorem existsUnique_edge_partner (hV : V ∈ U) (hL : L ∈ B V) :
    ∃! W, W ∈ U ∧ W ≠ V ∧ L ∈ B W := by
  obtain ⟨x, hx, hn⟩ := ((hb V hV).arc L hL).sdiff_nonempty
  have hxV := (hb V hV).edge_subset_frontier hL hx
  obtain ⟨W, hW, hWV, hxW⟩ := h.exists_partner hV hxV
  refine ⟨W, ⟨hW, hWV, ?_⟩, ?_⟩
  · rw [← (hb W hW).cover] at hxW
    obtain ⟨J, hJ, hxJ⟩ := hxW
    have he : L = J := by
      by_contra hne
      exact hn (h.edge_meet hM B hb L (mem_iUnion₂.mpr ⟨V, hV, hL⟩)
        J (mem_iUnion₂.mpr ⟨W, hW, hJ⟩) hne ⟨hx, hxJ⟩)
    exact he.symm ▸ hJ
  · rintro Z ⟨hZ, hZV, hLZ⟩
    by_contra hne
    exact hn (hM V hV Z hZ W hW hZV.symm hWV.symm hne
      ⟨⟨frontier_subset_closure hxV, frontier_subset_closure
        ((hb Z hZ).edge_subset_frontier hLZ hx)⟩, frontier_subset_closure hxW⟩)

end RegularOpenCover

end ANNS.Riemann
