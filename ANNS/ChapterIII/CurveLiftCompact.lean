module

public import ANNS.ChapterIII.CurveLiftCrossings
public import ANNS.ChapterIII.ResolutionPrefixLocal

/-! # ANNS III.2.71–72. III.2.72 including the finite tower and the full SNC inverse image on compact reduced curves -/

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

open Crossings

theorem simple_above (a : Over π A) (hf : FiniteMap π) (h : IsComplexManifold T)
    (hd : ∀ p, localDim R p ≤ 1) : Simple T (π.val.base ⁻¹' A) := by
  apply simple h _ (analytic_preimage a.analytic π)
  · exact a.dense
  intro y
  exact (FiniteDimension.pointwise π a.source a.target hf y).trans (hd _)

theorem finite_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) (hs : (singular R).Finite) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ),
      Steps π (singular R) n ∧ IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧ FiniteMap π ∧
      ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {m : ℕ | ¬ IsoOver (t.edge m) (preOpen (t.initial m) U)}.Finite := by
  obtain ⟨P,k,hp⟩ := finite_sequence h hr hd hs
  have b := P.over (CurveNormalization.modification h hr)
  obtain ⟨t,ht⟩ := Prefix.of_steps P.steps
  exact ⟨P.object,P.projection,P.length,P.steps,k,b,iso_regular b,simple_above b hp k hd,hp,
    t,ht,fun _ hu => t.locally_finite hu⟩

/-- Compactness of the singular locus suffices, even when the ambient
complex space has noncompact components of dimension zero or one. -/
theorem compact_singular_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ),
      Steps π (singular R) n ∧ IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧ FiniteMap π ∧
      ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {m : ℕ | ¬ IsoOver (t.edge m) (preOpen (t.initial m) U)}.Finite :=
  finite_2_72 h hr hd (hc.finite (Curve.centers h hr hd).1)

theorem compact_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) [CompactSpace R.space] :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ),
      Steps π (singular R) n ∧ IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧ FiniteMap π ∧
      ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {m : ℕ | ¬ IsoOver (t.edge m) (preOpen (t.initial m) U)}.Finite :=
  compact_singular_2_72 h hr hd (singular_closed R).isCompact

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
