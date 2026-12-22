module

public import ANNS.ChapterIII.FiniteChangeSequence

/-! # ANNS III.2.71–72. Choosing the next centre in the first compact set with remaining singularities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

open FiniteChange
open Filter
variable {D : CompactExhaustion R.space}

theorem singular_above (a : Over f (singular R)) (P : Lifted f (singular R))
    (y : P.object.space) (hy : y ∈ singular P.object) : P.projection.val.base y ∈ singular R := by
  by_contra h
  exact hy (smooth_preimage (P.over a) (smooth_off_singular R) y h)

theorem first (D : CompactExhaustion R.space) (P : Lifted f (singular R))
    (h : (singular P.object).Nonempty) :
    ∃ y ∈ singular P.object, ∀ j, ∀ p ∈ singular P.object,
      P.projection.val.base p ∈ D j → P.projection.val.base y ∈ D j := by
  have he : ∃ i, ∃ y ∈ singular P.object, P.projection.val.base y ∈ D i := by
    obtain ⟨y,hy⟩ := h
    obtain ⟨i,hi⟩ := D.exists_mem (P.projection.val.base y)
    exact ⟨i,y,hy,hi⟩
  obtain ⟨y,hy,hj⟩ := Nat.find_spec he
  exact ⟨y,hy,fun _ _ hp hq => D.subset (Nat.find_min' he ⟨_,hp,hq⟩) hj⟩

/-- A compatible single blow-up or an identity after termination, with progress
on every member of the exhaustion that still meets a singular fibre. -/
structure Move (D : CompactExhaustion R.space) (P : Lifted f (singular R)) where
  next : Lifted f (singular R)
  edge : next.object ⟶ P.object
  comp : next.projection = edge ≫ P.projection
  compatibility : P.lift = next.lift ≫ edge
  center : Over edge ∅ ∨ ∃ y ∈ singular P.object,
    Over edge {y} ∧ BlowsUp (vanishing P.object {y}) edge
  mono : P.Below next
  advance : ∀ j, ∀ y ∈ singular P.object, P.projection.val.base y ∈ D j →
    ∃ x ∈ D j ∩ singular R, level x P.eq < level x next.eq

theorem available (a : Over f (singular R)) (hf : FiniteMap f)
    (h : IsComplexManifold N) (hd : ∀ p, localDim N p ≤ 1)
    (D : CompactExhaustion R.space) (P : Lifted f (singular R)) : Nonempty (Move D P) := by
  have b := P.over a
  by_cases hs : (singular P.object).Nonempty
  · obtain ⟨y,hy,hj⟩ := first D P hs
    have hx := singular_above a P y hy
    obtain ⟨S,q,c,d⟩ := StrictBlowup.Coordinates.singular b.source b.sourceReduced (x := y) hy
    obtain ⟨v,ev,e',he,hlt⟩ := increase a hf h hd b P.eq hx hy c d
    have st := Stage.universal c (point_smooth b.source y) d
    let Q : Lifted f (singular R) :=
      ⟨S,q ≫ P.projection,v,P.length+1,P.steps.comp
        (.single st (singleton_subset_iff.mpr hx)),e'⟩
    exact ⟨Q,q,rfl,ev.symm,.inr ⟨y,hy,c,d⟩,he,
      fun j p hp hq => ⟨_,⟨hj j p hp hq,hx⟩,hlt⟩⟩
  exact ⟨P,𝟙 P.object,(Category.id_comp _).symm,(Category.comp_id _).symm,
    .inl (identity_over b.source b.sourceReduced),fun _ => le_rfl,
    fun _ p hp _ => (hs ⟨p,hp⟩).elim⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion
