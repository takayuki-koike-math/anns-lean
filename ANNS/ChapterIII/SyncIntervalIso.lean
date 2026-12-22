module

public import ANNS.ChapterIII.SyncSubintervalIso

/-! # ANNS III.2.71–72. No hidden changes between arbitrary cuts on a possibly noncompact open -/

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

theorem interval_iso_finite (a : OrderedBlowups π Z) (b : B ≤ C)
    (f : (betweenLabels B C (a.active U)).Finite)
    (g : betweenLabels B C (a.changes U) = ∅) :
    IsoOver (a.map b) (preOpen (a.level B).proj U) := by
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image (inclusion R U) (a.level B).proj
  obtain ⟨N,p,⟨e⟩⟩ := inverse_image d.lift (a.map b)
  have h : (betweenLabels B C (a.changes U)).Finite := by rw [g]; exact Set.finite_empty
  have z : inOrder _ h = [] := by
    rw [← List.length_eq_zero_iff,inOrder_length,g,Set.ncard_empty]
  have l := a.interval_changes b d e (OpenLift.incl_range _ _) (by rwa [OpenLift.incl_range]) h
  rw [z] at l
  apply (square_iso_iff e _).mp l.isIso_of_nil
  rw [d.full,OpenLift.incl_range]
  rfl

theorem interval_iso (a : OrderedBlowups π Z) (b : B ≤ C)
    (g : betweenLabels B C (a.changes U) = ∅) :
    IsoOver (a.map b) (preOpen (a.level B).proj U) := by
  let _ := remark_2_30 a.target.target
  apply iso_from_sections (a.modification b)
  intro x hx
  let p := (a.level B).proj
  obtain ⟨K,hk,v,s⟩ := exists_compact_subset U.isOpen (show p.val.base x ∈ U from hx)
  let V : Opens R.space := ⟨interior K,isOpen_interior⟩
  have h : betweenLabels B C (a.changes V) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro t ⟨i,j,m⟩
    exact g.le ⟨i,j,a.changes_mono (show V ≤ U from interior_subset.trans s) m⟩
  have f : (a.active V).Finite := (a.finite _ hk).subset (a.active_mono interior_subset)
  obtain ⟨d⟩ := identity_restriction (a.interval_iso_finite b (between_finite f) h)
  exact ⟨_,v,d.lift,d.on_id⟩

theorem interval_iso_iff (a : OrderedBlowups π Z) (b : B ≤ C) :
    IsoOver (a.map b) (preOpen (a.level B).proj U) ↔
      betweenLabels B C (a.changes U) = ∅ :=
  ⟨a.interval_no_changes b,a.interval_iso b⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
