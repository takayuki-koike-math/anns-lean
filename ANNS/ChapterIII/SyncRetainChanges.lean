module

public import ANNS.ChapterIII.SyncSkipTrivial

/-! # ANNS III.2.71–72. Any finite sorted list retaining all non-isomorphic stages suffices -/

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
variable {V W : Opens R.space} {x : R.space} {F : ℚ → Set R.space}

namespace OrderedBlowups

variable [LocallyRingedSpace.IsOpenImmersion i.val]

/-- Non-isomorphic stages are required. Any subset of the other visible
centers is allowed, provided the chosen list is finite. -/
theorem retain (a : OrderedBlowups π Z) (b : B ≤ C)
    (u : range i.val.base = (U : Set R.space))
    (o : l.Pairwise (· < ·))
    (m : ∀ t, t ∈ l → t ∈ betweenLabels B C (a.active U))
    (h : ∀ t, t ∈ betweenLabels B C (a.changes U) → t ∈ l) :
    a.Segment i B C l := by
  induction l generalizing B with
  | nil =>
    apply Segment.skip_iso b u
    · exact Set.eq_empty_of_forall_notMem fun t ht => List.not_mem_nil (h t ht)
    exact a.empty_segment le_rfl fun _ x y => (x y).elim
  | cons t r ih =>
    obtain ⟨before,sorted⟩ := List.pairwise_cons.mp o
    obtain ⟨f,g,v⟩ := m t List.mem_cons_self
    have j : B ≤ LowerSet.Iio t :=
      fun y e => show y < t from lt_of_not_ge fun w => f (B.lower w e)
    have k : LowerSet.Iic t ≤ C := fun y e => C.lower (show y ≤ t from e) g
    apply Segment.skip_iso j u
    · apply Set.eq_empty_of_forall_notMem
      rintro y ⟨x,l,z⟩
      have yt : y < t := l
      rcases List.mem_cons.mp (h y ⟨x,C.lower yt.le g,z⟩) with rfl | q
      · exact lt_irrefl _ yt
      exact yt.asymm (before y q)
    apply a.cons_segment le_rfl (fun _ x y => (x y).elim) (by rw [u]; exact v)
    apply ih k sorted
    · intro y hy
      have r := m y (List.mem_cons_of_mem _ hy)
      exact ⟨not_le.mpr (before y hy),r.2⟩
    rintro y ⟨x,w,z⟩
    have e : y ∉ B := fun l => x (le_of_lt (show y < t from j l))
    rcases List.mem_cons.mp (h y ⟨e,w,z⟩) with rfl | r
    · exact (x (le_refl y)).elim
    exact r

theorem required_segment (a : OrderedBlowups π Z) (b : B ≤ C)
    (u : range i.val.base = (U : Set R.space))
    (g : (betweenLabels B C (a.changes U)).Finite) :
    a.Segment i B C (inOrder _ g) :=
  a.retain b u (inOrder_sorted g).pairwise
    (fun _ v => a.interval_subset B C U ((mem_inOrder g).mp v))
    (fun _ v => (mem_inOrder g).mpr v)

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
