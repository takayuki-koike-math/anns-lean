module

public import ANNS.ChapterIII.SyncAvoidCenters

/-! # ANNS III.2.71–72. Simultaneous stability of centers and non-isomorphic stages up to the boundary -/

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

/-- The larger set does not introduce any new centers or new non-isomorphisms. -/
structure Stable (a : OrderedBlowups π Z) (K : Set R.space) (U : Opens R.space) : Prop where
  inside : K ⊆ U
  compact : IsCompact (closure (U : Set R.space))
  centers : a.active (closure (U : Set R.space)) = a.active K
  nontrivial : a.meeting (closure (U : Set R.space)) = a.meeting K

theorem stable_window (a : OrderedBlowups π Z) (c : IsCompact K) (u : K ⊆ V) :
    ∃ U : Opens R.space, closure (U : Set R.space) ⊆ V ∧ a.Stable K U := by
  let _ := a.target.target.hausdorff
  let _ := remark_2_30 a.target.target
  obtain ⟨B,k,hb⟩ := avoid_missed a.support a.locallyFinite a.closed K
  obtain ⟨C,m,hc⟩ := avoid_missed a.changeSupport a.changeSupport_locallyFinite
    a.changeSupport_closed K
  have i : K ⊆ (V : Set R.space) ∩ ((B : Set R.space) ∩ C) :=
    subset_inter u (subset_inter k m)
  obtain ⟨L,hL,j,l⟩ := exists_compact_between c (V.isOpen.inter (B.isOpen.inter C.isOpen)) i
  have f := closure_minimal (interior_subset (s := L)) hL.isClosed
  have w := f.trans l
  let U : Opens R.space := ⟨interior L,isOpen_interior⟩
  refine ⟨U,w.trans inter_subset_left,j,hL.of_isClosed_subset isClosed_closure f,?_,?_⟩
  · exact Subset.antisymm (fun t => hb (w.trans (inter_subset_right.trans inter_subset_left)) t)
      (a.active_mono (j.trans subset_closure))
  exact Subset.antisymm (fun t => hc (w.trans (inter_subset_right.trans inter_subset_right)) t)
    (a.meeting_mono (j.trans subset_closure))

theorem Stable.between (b : a.Stable K U) {L : Set R.space} (k : K ⊆ L)
    (u : L ⊆ closure (U : Set R.space)) :
    a.active L = a.active K ∧ a.meeting L = a.meeting K :=
  ⟨Subset.antisymm ((a.active_mono u).trans b.centers.le) (a.active_mono k),
    Subset.antisymm ((a.meeting_mono u).trans b.nontrivial.le) (a.meeting_mono k)⟩

theorem Stable.changes (b : a.Stable K U) (k : K ⊆ V) (u : V ≤ U) :
    a.changes V = a.meeting K :=
  (a.meeting_open V).symm.trans (b.between k (Set.Subset.trans u subset_closure)).2

theorem Stable.visible (b : a.Stable K U) (k : K ⊆ V) (u : V ≤ U) :
    a.active V = a.active K :=
  (b.between k (Set.Subset.trans u subset_closure)).1

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
