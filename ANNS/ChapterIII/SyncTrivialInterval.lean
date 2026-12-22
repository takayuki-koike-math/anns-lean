module

public import ANNS.ChapterIII.SyncChangeSupport

/-! # ANNS III.2.71–72. A trivial composite has only trivial transitions over the open -/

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

/-- Triviality of a later projection gives a section of every earlier
projection. Reducedness and density make these genuine isomorphisms. -/
theorem earlier_square [LocallyRingedSpace.IsOpenImmersion i.val]
    (d : Square i (𝟙 G) (a.level C).proj) (l : B ≤ C) :
    Nonempty (Square i (𝟙 G) (a.level B).proj) := by
  apply section_square (a.proper B) (v := d.lift ≫ a.map l)
  rw [Category.assoc,a.comm,d.on_id]

theorem trivial_transition (h : IsoOver (a.level C).proj U) (l : B ≤ E) (g : E ≤ C) :
    IsoOver (a.map l) (preOpen (a.level B).proj U) := by
  obtain ⟨d⟩ := identity_restriction h
  obtain ⟨b⟩ := earlier_square d (l.trans g)
  obtain ⟨e⟩ := earlier_square d g
  obtain ⟨x,_⟩ := relative_square (a.proper B) (a.proper E) (a.comm l) b
    (p₁ := 𝟙 _) (by rw [Category.id_comp]; exact e)
  apply iso_region x
  rw [b.full,OpenLift.incl_range]
  exact Subset.rfl

theorem no_changes_of_iso (a : OrderedBlowups π Z) (h : IsoOver π U) :
    a.changes U = ∅ := by
  have w : IsoOver (a.level ⊤).proj U := by rw [a.last]; exact h
  exact Set.eq_empty_of_forall_notMem fun t ht =>
    ht (trivial_transition w (Labels.adjacent t) le_top)

theorem ChainAt.isIso_of_nil (k : a.ChainAt i q p []) : IsIso p := by
  cases k with
  | endIso m =>
    obtain ⟨u,rfl⟩ := iso_of_empty m
    infer_instance

theorem no_changes_square [LocallyRingedSpace.IsOpenImmersion i.val]
    (u : range i.val.base = (U : Set R.space)) (g : a.changes U = ∅)
    (f : (a.active (range i.val.base)).Finite) :
    Nonempty (Square i (𝟙 G) π) := by
  have c : (a.changes U).Finite := by rw [g]; exact Set.finite_empty
  have e : a.changed U c = [] := by
    rw [← List.length_eq_zero_iff,length_changed,g,Set.ncard_empty]
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image i π
  have l := chain_of_changes d u f c
  rw [e] at l
  have := l.isIso_of_nil
  exact move_domain d (asIso q) (w := 𝟙 _) (Category.comp_id q).symm

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
