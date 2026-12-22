module

public import ANNS.ChapterIII.SyncMoveIdentification

/-! # ANNS III.2.71–72. Removing exactly the isomorphic steps of a labelled chain -/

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

/-- Filter by failure of isomorphism on the full inverse image, rather than
by nonemptiness of the restricted center. The underlying arrow stays fixed. -/
theorem ChainAt.filter (k : a.ChainAt i q p l) (u : range i.val.base = (U : Set R.space)) :
    a.ChainAt i q p (l.filter fun t => decide (t ∈ a.changes U)) := by
  induction k with
  | endIso m => exact .endIso m
  | @blow J N P q p f l t d e hit tail ih =>
    by_cases h : t ∈ a.changes U
    · rw [List.filter_cons_of_pos (by simpa using h)]
      exact .blow d e hit ih
    rw [List.filter_cons_of_neg (by simpa using h)]
    have h' : IsIso p := not_not.mp (mt (changes_iff u d e).mpr h)
    exact ih.post_iso (asIso p) (w := q) rfl

theorem changed_stage (h : t ∈ a.changes U) (u : range i.val.base = (U : Set R.space))
    (d : Square i q (a.level (LowerSet.Iio t)).proj)
    (e : Square d.lift p (a.map (Labels.adjacent t))) :
    ¬ IsIso p ∧ (d.lift.val.base ⁻¹' a.center t).Nonempty ∧
      Smooth J (d.lift.val.base ⁻¹' a.center t) ∧
      BlowsUp (vanishing J (d.lift.val.base ⁻¹' a.center t)) p := by
  have k := stage_pull e (a.stage t)
  refine ⟨(changes_iff u d e).mp h,(full_hit d).mpr ?_,k.smooth,RegularCenter.universal k⟩
  rw [u]
  exact a.changes_subset U h

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
