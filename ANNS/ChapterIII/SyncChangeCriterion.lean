module

public import ANNS.ChapterIII.SyncTrivialInterval

/-! # ANNS III.2.71–72. Isomorphism over an arbitrary open if and only if no stage changes there -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}

namespace OrderedBlowups

theorem iso_of_no_changes (g : a.changes U = ∅) : IsoOver π U := by
  let _ := remark_2_30 a.target.target
  apply iso_from_sections a.target
  intro x hx
  obtain ⟨K,hk,m,s⟩ := exists_compact_subset U.isOpen hx
  let V : Opens R.space := ⟨interior K,isOpen_interior⟩
  let i := inclusion R V
  have u : range i.val.base = (V : Set R.space) := OpenLift.incl_range _ _
  have f : (a.active (range i.val.base)).Finite :=
    (a.finite K hk).subset (a.active_mono (u.le.trans interior_subset))
  have e : a.changes V = ∅ := Set.eq_empty_of_subset_empty
    ((a.changes_mono (show V ≤ U from interior_subset.trans s)).trans g.le)
  obtain ⟨d⟩ := no_changes_square u e f
  exact ⟨V,m,d.lift,d.on_id⟩

theorem iso_iff_no_changes (a : OrderedBlowups π Z) :
    IsoOver π U ↔ a.changes U = ∅ :=
  ⟨a.no_changes_of_iso,iso_of_no_changes⟩

theorem iso_iff_disjoint (a : OrderedBlowups π Z) :
    IsoOver π U ↔ Disjoint (U : Set R.space) (⋃ t, a.changeSupport t) := by
  rw [a.iso_iff_no_changes,Set.disjoint_left]
  constructor
  · intro g x hx v
    obtain ⟨t,ht⟩ := mem_iUnion.mp v
    exact g.le (ht U hx)
  intro g
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨x,hx,h⟩ := changes_meet.mp ht
  exact g hx (mem_iUnion.mpr ⟨t,h⟩)

theorem changes_union_closed (a : OrderedBlowups π Z) :
    IsClosed (⋃ t, a.changeSupport t) :=
  a.changeSupport_locallyFinite.isClosed_iUnion (a.changeSupport_closed)

theorem in_change_union {x : R.space} :
    x ∈ ⋃ t, a.changeSupport t ↔ ∀ V : Opens R.space, x ∈ V → ¬ IsoOver π V := by
  constructor
  · intro g V hx v
    exact Set.disjoint_left.mp (a.iso_iff_disjoint.mp v) hx g
  intro h
  by_contra e
  let W : Opens R.space := ⟨_,a.changes_union_closed.isOpen_compl⟩
  exact h W e (a.iso_iff_disjoint.mpr (Set.disjoint_left.mpr fun _ hx g => hx g))

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
