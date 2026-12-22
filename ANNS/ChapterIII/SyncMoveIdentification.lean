module

public import ANNS.ChapterIII.SyncSquareIso

/-! # ANNS III.2.71–72. Absorbing an isomorphism into the following full restriction -/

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

/-- Change the domain of the restricted map by an isomorphism. -/
theorem move_domain (d : Square i q π) (b : J ≅ L) {w : L ⟶ G}
    (e : q = b.hom ≫ w) : Nonempty (Square i w π) := by
  let _ := iso_open b.symm
  refine ⟨b.inv ≫ d.lift,comp_open b.symm.hom d.lift,?_,?_⟩
  · rw [Category.assoc,d.comm,e,Category.assoc,Iso.inv_hom_id_assoc]
  rw [← d.full]
  change range (d.lift.val.base ∘ b.inv.val.base) = _
  have h : Function.Surjective b.inv.val.base := (underlyingHomeo b.symm).surjective
  rw [Set.range_comp,h.range_eq,image_univ]

namespace OrderedBlowups.ChainAt

/-- If the preceding arrow over the same open is an isomorphism, it
can be omitted from the list without changing the composite. -/
theorem post_iso (k : a.ChainAt i q p l) (b : J ≅ L) {w : L ⟶ G}
    (z : q = b.hom ≫ w) :
    a.ChainAt i w (p ≫ b.hom) l := by
  cases k with
  | endIso m =>
    let _ := iso_open b.symm
    have h := space_out b.symm.hom m.target
    have g := ReducedFunctions.reduced_open b.symm.hom m.targetReduced
    obtain ⟨f,rfl⟩ := iso_of_empty m
    exact .endIso (iso_over m.source h m.sourceReduced g (f ≪≫ b))
  | @blow _ N P _ u f l t d e hit tail =>
    obtain ⟨d'⟩ := move_domain d b z
    have v := d.compose e
    rw [a.comm,z,← Category.assoc] at v
    obtain ⟨e',_⟩ := relative_square (a.proper _) (a.proper _) (a.comm (Labels.adjacent t)) d' v
    rw [Category.assoc]
    apply ChainAt.blow d' e' ((full_hit d').mpr ((full_hit d).mp hit))
    rwa [Category.assoc,← z]

end OrderedBlowups.ChainAt

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
