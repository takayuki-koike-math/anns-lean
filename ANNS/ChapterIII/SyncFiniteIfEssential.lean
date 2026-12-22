module

public import ANNS.ChapterIII.SyncFiniteChanges

/-! # ANNS III.2.71–72. Compact non-isomorphism locus suffices without compactness of all centers -/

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

theorem length_of_finitely_many (a : OrderedBlowups π Z) (g : (a.changes ⊤).Finite) :
    a.ChainAt (𝟙 R) (𝟙 R) π (a.changed ⊤ g) ∧ Steps π Z (a.changes ⊤).ncard := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  exact ⟨a.of_finite_changes Set.range_id g (identitySquare π),
    a.length_of_finite_changes Set.range_id g (identitySquare π)⟩

theorem finite_if_compact_away (a : OrderedBlowups π Z) (c : IsCompact K)
    (v : ∀ x ∉ K, ∃ V : Opens R.space, x ∈ V ∧ IsoOver π V) :
    (a.changes ⊤).Finite := by
  refine (a.meeting_finite c).subset ?_
  intro t ht
  obtain ⟨x,_,hx⟩ := changes_meet.mp ht
  refine ⟨x,?_,hx⟩
  by_contra e
  obtain ⟨V,hv,k⟩ := v x e
  exact (a.no_changes_of_iso k).le (hx V hv)

/-- A compact exceptional set for the given morphism suffices. It can
differ from the prescribed Z of the ordered blowup construction. -/
theorem finite_if_compact_exceptional (a : OrderedBlowups π Z) (h : Over π K) (c : IsCompact K) :
    (a.changes ⊤).Finite ∧ Steps π Z (a.changes ⊤).ncard ∧
      ∃ l : List ℚ, l.SortedLT ∧
      (∀ t, t ∈ l ↔ ¬ IsIso (a.map (Labels.adjacent t))) ∧ a.ChainAt (𝟙 R) (𝟙 R) π l := by
  have g := a.finite_if_compact_away c (fun _ e => ⟨_,e,h.off⟩)
  have w := a.length_of_finitely_many g
  exact ⟨g,w.2,_,changed_sorted g,fun t =>
    (mem_changed g).trans (Set.ext_iff.mp a.global_changes t),w.1⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
