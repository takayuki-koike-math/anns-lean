module

public import ANNS.ChapterIII.SyncIntervalIso

/-! # ANNS III.2.71–72. Skipping whole intervals of locally isomorphic stages -/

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

theorem lift_across (a : OrderedBlowups π Z) (b : B ≤ C)
    (u : range i.val.base = (U : Set R.space))
    (h : betweenLabels B C (a.changes U) = ∅) (d : Square i q (a.level B).proj) :
    Nonempty (Square i q (a.level C).proj) := by
  obtain ⟨P,g,⟨e⟩⟩ := inverse_image d.lift (a.map b)
  have w : IsIso g :=
    (square_iso_iff e (U := preOpen (a.level B).proj U) (by rw [d.full,u]; rfl)).mpr
      (a.interval_iso b h)
  obtain ⟨j⟩ := move_domain e (asIso g) (w := 𝟙 _) (Category.comp_id g).symm
  have z := d.compose j
  rw [a.comm,Category.id_comp] at z
  exact ⟨z⟩

theorem Segment.skip_iso (b : B ≤ E) (u : range i.val.base = (U : Set R.space))
    (h : betweenLabels B E (a.changes U) = ∅) (g : a.Segment i E C l) :
    a.Segment i B C l := by
  intro J q d
  obtain ⟨e⟩ := a.lift_across b u h d
  exact g _ _ e

theorem Segment.realize (b : B ≤ C) (d : Square i q (a.level B).proj)
    (e : Square d.lift p (a.map b)) (h : a.Segment i B C l) :
    a.ChainAt i q p l := by
  obtain ⟨L,w,⟨g⟩,k⟩ := h _ _ d
  obtain ⟨s,_⟩ := relative_square (a.proper B) (a.proper C) (a.comm b) d g
  obtain ⟨u,_,v⟩ := compare_square e s
  have z := OpenRestriction.modification e (a.modification b)
  rw [← v]
  exact k.pre_iso u z.source z.sourceReduced

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
