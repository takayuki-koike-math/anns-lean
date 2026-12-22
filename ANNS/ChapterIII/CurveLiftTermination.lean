module

public import ANNS.ChapterIII.CurveLiftMaximal

/-! # ANNS III.2.71–72. Point blow-ups terminate over any prescribed finite set on a reduced curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup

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

theorem Lifted.finite (P : Lifted f A) (a : Over f A) (hf : FiniteMap f) :
    FiniteMap P.projection :=
  finite_factor (P.over a) hf (finite_lift (P.over a) hf a.onto P.eq).2 P.eq

theorem Lifted.regular (P : Lifted f A) (a : Over f A) (hf : FiniteMap f)
    (h : IsComplexManifold N) (hd : ∀ p, localDim N p ≤ 1)
    (hm : P.MaximalOn K) (y : P.object.space) (hy : P.projection.val.base y ∈ A)
    (hk : P.projection.val.base y ∈ K) : NonSingularAt P.object y := by
  by_contra ht
  have c := P.over a
  obtain ⟨S,q,b,d⟩ := StrictBlowup.Coordinates.singular c.source c.sourceReduced (x := y) ht
  obtain ⟨v,_,e',he,hlt⟩ := increase a hf h hd c P.eq hy ht b d
  have st := Stage.universal b (point_smooth c.source y) d
  let Q : Lifted f A :=
    ⟨S,q ≫ P.projection,v,P.length+1,P.steps.comp
      (.single st (singleton_subset_iff.mpr hy)),e'⟩
  exact hlt.not_ge (hm Q he _ hk)

theorem Lifted.manifold (P : Lifted f A) (a : Over f A) (hf : FiniteMap f)
    (h : IsComplexManifold N) (hd : ∀ p, localDim N p ≤ 1)
    (hm : P.MaximalOn A) (ha : SmoothOff R A) : IsComplexManifold P.object := by
  apply (manifold_iff_nonSingular (P.over a).source).mpr
  intro y
  by_cases hy : P.projection.val.base y ∈ A
  · exact P.regular a hf h hd hm y hy hy
  · exact smooth_preimage (P.over a) ha y hy

theorem smooth_off_singular (R : LocRingSpC) : SmoothOff R (singular R) :=
  fun _ h => not_not.mp h

/-- The modification is given as an actual finite sequence of smooth-centre
blow-ups, with the normalization mapping to its source. -/
theorem finite_sequence (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) (hs : (singular R).Finite) :
    ∃ P : Lifted (Normalization.ν h hr) (singular R),
      IsComplexManifold P.object ∧ FiniteMap P.projection := by
  have a := CurveNormalization.modification h hr
  have hf := Normalization.finite_map h hr
  obtain ⟨P,hP⟩ := maximize a hf hs
  refine ⟨P,P.manifold a hf (CurveNormalization.normalization_smooth h hr hd)
    ?_ hP (smooth_off_singular _),P.finite a hf⟩
  intro p
  exact (FiniteDimension.pointwise _ a.source h hf p).trans (hd _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
