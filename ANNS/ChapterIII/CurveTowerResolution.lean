module

public import ANNS.ChapterIII.CurveTowerLocal

/-! # ANNS III.2.71–72. III.2.72 on arbitrary reduced complex curves by a locally finite tower of point blow-ups -/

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

open Crossings
open Normalization (ν space)

theorem stationary (t : Tower f A) (hc : IsCompact A) : Prefix.Stationary t := by
  filter_upwards [t.finite A hc] with n hn
  obtain ⟨B,hb,hv,he⟩ := hn
  rw [sdiff_self,preimage_empty] at hb
  rw [Set.eq_empty_of_subset_empty hb] at hv he
  exact ⟨hv,he⟩

/-- No compactness, pure dimension or ambient embedding hypothesis.
The final map is the fixed normalization and the centres are singletons. -/
theorem normalization_tower (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) :
    IsComplexManifold (space h hr) ∧ Over (ν h hr) (singular R) ∧
      IsoOver (ν h hr) (smoothOpen R) ∧ Simple (space h hr) ((ν h hr).val.base ⁻¹' singular R) ∧
      ∃ t : Tower (ν h hr) (singular R), PointCenters t ∧
        (IsCompact (singular R) → Prefix.Stationary t ∧ ∃ m, Steps (ν h hr) (singular R) m) ∧
        ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
          {n : ℕ | ¬ IsoOver (t.edge n) (preOpen (t.initial n) U)}.Finite := by
  have a := CurveNormalization.modification h hr
  have k := CurveNormalization.normalization_smooth h hr hd
  have hf := Normalization.finite_map h hr
  obtain ⟨t,ht⟩ := exists_tower a hf hd k
  exact ⟨k,a,iso_regular a,simple_above a hf k hd,t,ht,
    fun hc => ⟨stationary t hc,t.compact hc⟩,fun _ hu => t.locally_finite hu⟩

theorem desingularization_input (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower π (singular R)) := by
  obtain ⟨k,_,_,_,t,_⟩ := normalization_tower h hr hd
  exact ⟨_,_,k,⟨t⟩⟩

theorem remark_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (hd : ∀ p, localDim R p ≤ 1) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
      ∃ t : Tower π (singular R), PointCenters t ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {n : ℕ | ¬ IsoOver (t.edge n) (preOpen (t.initial n) U)}.Finite := by
  obtain ⟨k,a,e,b,t,ht,_,hf⟩ := normalization_tower h hr hd
  exact ⟨_,_,k,a,e,b,t,ht,hf⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion
