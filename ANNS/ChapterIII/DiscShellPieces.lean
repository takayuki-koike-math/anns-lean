module

public import ANNS.ChapterIII.RegularDiscs

/-! # The portion of each disc left by the earlier discs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology ANNS.SimplicialStars ANNS.Riemann
open scoped Classical Manifold ContDiff
namespace ANNS.ChapterIII.Triangulations.OpenCurve

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {V : X → Set X}

namespace Family

variable (C : Family X V) {i j : C.I}


abbrev inside (i : C.I) := (C.disk i).openDisc (C.r i)
abbrev block (i : C.I) := (C.disk i).closedDisc (C.r i)
abbrev rim (i : C.I) := (C.disk i).circle (C.r i)

def prior (i : C.I) := ⋃ j ∈ {j | C.rank j < C.rank i}, C.block j
def piece (i : C.I) := C.inside i \ C.prior i

theorem pos (i : C.I) : 0 < (C.r i).val := (C.disk i).radius_pos.trans (C.r i).property.1

theorem bound (i : C.I) : (C.r i).val ≤ 2 * (C.disk i).radius := (C.r i).property.2.le

theorem inside_sub (i : C.I) : C.inside i ⊆ C.block i :=
  (C.disk i).openDisc_subset_closedDisc _

theorem reserved (i : C.I) : C.block i ⊆ (C.disk i).closedDisc (2 * (C.disk i).radius) :=
  image_mono (Metric.closedBall_subset_closedBall (C.bound i))

theorem block_finite : LocallyFinite C.block := C.finite_near.subset C.reserved

theorem earlier (h : C.rank j < C.rank i) : C.block j ⊆ C.prior i :=
  fun _ hx => mem_iUnion₂.mpr ⟨j,h,hx⟩

theorem disj (h : C.rank j < C.rank i) : Disjoint (C.piece i) (C.block j) :=
  disjoint_left.mpr fun _ hx h' => hx.2 (C.earlier h h')

theorem disjoint : Pairwise (fun i j => Disjoint (C.piece i) (C.piece j)) := by
  intro i j h
  rcases (C.rank.injective.ne h).lt_or_gt with e|e
  · exact ((C.disj e).mono_right (sdiff_subset.trans (C.inside_sub i))).symm
  exact (C.disj e).mono_right (sdiff_subset.trans (C.inside_sub j))

theorem away (h : C.rank j < C.rank i) : Disjoint (closure (C.piece i)) (C.inside j) :=
  ((C.disj h).mono_right (C.inside_sub j)).closure_left
    ((C.disk j).isOpen_openDisc (C.bound j))

variable [T2Space X]

theorem finite_prior (i : C.I) : IsClosed (C.prior i) :=
  (C.toCover.finite_earlier _).isClosed_biUnion fun j _ =>
    ((C.disk j).isCompact_closedDisc (C.bound j)).isClosed

theorem open_piece (i : C.I) : IsOpen (C.piece i) :=
  ((C.disk i).isOpen_openDisc (C.bound i)).sdiff (C.finite_prior i)

theorem panel_sub (i : C.I) : closure (C.piece i) ⊆ C.block i :=
  closure_minimal (sdiff_subset.trans (C.inside_sub i))
    ((C.disk i).isCompact_closedDisc (C.bound i)).isClosed

theorem compact_piece (i : C.I) : IsCompact (closure (C.piece i)) :=
  ((C.disk i).isCompact_closedDisc (C.bound i)).of_isClosed_subset isClosed_closure (C.panel_sub i)

theorem local_pieces : LocallyFinite (fun i => closure (C.piece i)) :=
  C.block_finite.subset C.panel_sub

theorem cover_pieces : (⋃ i, closure (C.piece i)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨j,hj⟩ := C.cover x
  have hn : {i | x ∈ C.block i}.Nonempty :=
    ⟨j,C.inside_sub j ((C.disk j).openDisc_mono (C.r j).property.1.le hj)⟩
  obtain ⟨i,hi,hmin⟩ := Set.exists_min_image _ C.rank (C.block_finite.point_finite x) hn
  have hp : x ∉ C.prior i := by
    intro h
    obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp h
    exact not_lt_of_ge (hmin _ hx) hk
  refine mem_iUnion.mpr ⟨i,?_⟩
  have he : x ∈ closure (C.inside i) := by
    rw [inside,(C.disk i).closure_openDisc (C.pos i) (C.bound i)]
    exact hi
  rw [mem_closure_iff] at he ⊢
  intro O ho hx
  obtain ⟨y,⟨hy,hn⟩,hy'⟩ := he _ (ho.inter (C.finite_prior i).isOpen_compl) ⟨hx,hp⟩
  exact ⟨y,hy,hy',hn⟩

theorem frontier_sub (i : C.I) : frontier (C.piece i) ⊆ ⋃ j ∈ {j | C.rank j ≤ C.rank i}, C.rim j := by
  rw [(C.open_piece i).frontier_eq]
  rintro x ⟨hx,hn⟩
  by_cases h : x ∈ C.inside i
  · obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (show x ∈ C.prior i from by_contra fun hp => hn ⟨h,hp⟩)
    refine mem_iUnion₂.mpr ⟨j,Nat.le_of_lt hj,?_⟩
    rw [rim,← (C.disk j).closedDisc_sdiff_openDisc (C.bound j)]
    exact ⟨hx',disjoint_left.mp (C.away hj) hx⟩
  refine mem_iUnion₂.mpr ⟨i,Nat.le_refl _,?_⟩
  rw [rim,← (C.disk i).closedDisc_sdiff_openDisc (C.bound i)]
  exact ⟨C.panel_sub i hx,h⟩

theorem inter_rim (h : C.rank i < C.rank j) :
    closure (C.piece i) ∩ closure (C.piece j) ⊆ C.rim i := by
  rw [rim,← (C.disk i).closedDisc_sdiff_openDisc (C.bound i)]
  exact fun _ hx => ⟨C.panel_sub _ hx.1,disjoint_left.mp (C.away h) hx.2⟩

theorem triple (i j k : C.I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (closure (C.piece i) ∩ closure (C.piece j) ∩ closure (C.piece k)).Finite := by
  have haux {a b c : C.I} (hab : C.rank a < C.rank b) (hbc : C.rank b < C.rank c) :
      (closure (C.piece a) ∩ closure (C.piece b) ∩ closure (C.piece c)).Finite :=
    (C.pair a b (fun e => hab.ne (congrArg C.rank e))).subset fun _ hx =>
      ⟨C.inter_rim hab hx.1,C.inter_rim hbc ⟨hx.1.2,hx.2⟩⟩
  rcases (C.rank.injective.ne hij).lt_or_gt with h|h
  · rcases (C.rank.injective.ne hjk).lt_or_gt with g|g
    · exact haux h g
    rcases (C.rank.injective.ne hik).lt_or_gt with e|e
    · exact (haux e g).subset fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
    exact (haux e h).subset fun _ hx => ⟨⟨hx.2,hx.1.1⟩,hx.1.2⟩
  rcases (C.rank.injective.ne hik).lt_or_gt with g|g
  · exact (haux h g).subset fun _ hx => ⟨⟨hx.1.2,hx.1.1⟩,hx.2⟩
  rcases (C.rank.injective.ne hjk).lt_or_gt with e|e
  · exact (haux e g).subset fun _ hx => ⟨⟨hx.1.2,hx.2⟩,hx.1.1⟩
  exact (haux e h).subset fun _ hx => ⟨⟨hx.2,hx.1.2⟩,hx.1.1⟩

end Family
end ANNS.ChapterIII.Triangulations.OpenCurve
