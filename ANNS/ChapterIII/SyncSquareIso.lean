module

public import ANNS.ChapterIII.SyncOrderedResolutionTheorem

/-! # ANNS III.2.71–72. Detecting trivial stages on a full inverse image -/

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

/-- Isomorphism of the arrow in any full restriction to an open immersion
is equivalent to isomorphism over the corresponding open subset. -/
theorem square_iso_iff [LocallyRingedSpace.IsOpenImmersion i.val]
    (d : Square i q π) (u : range i.val.base = (U : Set R.space)) :
    IsIso q ↔ IsoOver π U := by
  obtain ⟨e,he⟩ := compare_open i (inclusion R U) (u.trans (OpenLift.incl_range _ _).symm)
  obtain ⟨g,hg⟩ := compare_open d.lift (inclusion T (preOpen π U)) (by
    rw [d.full,u,OpenLift.incl_range]; rfl)
  constructor
  · intro h
    refine ⟨g.symm ≪≫ asIso q ≪≫ e,?_⟩
    change (g.inv ≫ q ≫ e.hom) ≫ _ = _
    rw [Category.assoc,Category.assoc,he,← d.comm,← hg,Category.assoc,Iso.inv_hom_id_assoc]
  rintro ⟨b,hb⟩
  have := OpenLift.mono i
  have f : q = (g ≪≫ b ≪≫ e.symm).hom := by
    apply (cancel_mono i).mp
    change q ≫ i = (g.hom ≫ b.hom ≫ e.inv) ≫ i
    rw [← d.comm,← hg,← he,Category.assoc,Category.assoc,Category.assoc,
      Iso.inv_hom_id_assoc,hb]
  rw [f]
  infer_instance

namespace OrderedBlowups

theorem changes_iff (u : range i.val.base = (U : Set R.space))
    (d : Square i q (a.level (LowerSet.Iio t)).proj)
    (e : Square d.lift p (a.map (Labels.adjacent t))) :
    t ∈ a.changes U ↔ ¬ IsIso p := by
  apply not_congr
  symm
  apply square_iso_iff e
  rw [d.full,u]
  rfl

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
