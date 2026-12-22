module

public import ANNS.ChapterIII.SyncChangedSingular
public import ANNS.ChapterIII.SyncAnalyticBad

/-! # ANNS III.2.71–72. Exactly where the blowup of a possibly nonradical ideal is an isomorphism -/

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
open QuotientCoherence (germAt local_relations)
variable {I : DefiningIdeal R} {A : Type} [CommRing A] [IsLocalRing A]
    {ι : Type} [Fintype ι] {n m : ℕ}

namespace PrincipalTest

/-- A lift of an open immersion to a blowup forces the ideal on its
image to be locally principal, even if the original base is singular. -/
theorem principal_of_lift (b : BlowsUp I π) [LocallyRingedSpace.IsOpenImmersion i.val]
    {v : G ⟶ T} (e : v ≫ π = i) (y : G.space) :
    (I.atPoint (i.val.base y)).IsPrincipal := by
  apply (principal_open i y).mp
  have l : extendIdeal i I = extendIdeal v (extendIdeal π I) :=
    (congrArg (fun g => extendIdeal g I) e.symm).trans (extend_comp v π I)
  rw [l]
  apply principal_extended
  obtain ⟨z,_,h⟩ := (invertible_iff_local.mp b.invertible).germs (v.val.base y)
  exact ⟨⟨z,h⟩⟩

theorem iso_iff_avoids (f : LocallyFinitelyGenerated I.asModule)
    (b : BlowsUp I π) (w : Over π I.support) :
    IsoOver π U ↔ Disjoint (U : Set R.space) (SurfaceDescent.bad I) := by
  rw [Set.disjoint_left]
  let i := inclusion R U
  constructor
  · intro m x hx g
    obtain ⟨d⟩ := identity_restriction m
    exact g (principal_of_lift b d.on_id ⟨x,hx⟩)
  intro v
  have u : Modules.Invertible (extendIdeal i I).asModule := by
    apply invertible_reduced (space_out i w.target)
      (ReducedFunctions.reduced_open i w.targetReduced) (extend_finite i f)
    · rw [extend_support,← preimage_compl]
      exact w.downstairs.preimage (embedding i).isOpenMap
    intro y
    exact (principal_open i y).mpr (not_not.mp (v y.property))
  obtain ⟨t,e,_⟩ := b.universal i (space_out i w.target) u
  obtain ⟨d⟩ := section_square w e
  exact (square_iso_iff d (OpenLift.incl_range _ _)).mp (by infer_instance)

theorem stage_iff_avoids (b : Stage π Z) :
    IsoOver π U ↔ Disjoint (U : Set R.space) (SurfaceDescent.bad (vanishing R Z)) :=
  iso_iff_avoids (finite_vanishing b.over.target b.over.analytic)
    (RegularCenter.universal b) (by rw [support_vanishing b.over.analytic]; exact b.over)

end PrincipalTest

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
