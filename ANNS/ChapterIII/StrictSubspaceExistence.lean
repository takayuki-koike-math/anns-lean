module

public import ANNS.ChapterIII.StrictSubspaceUniversal

/-! # ANNS III.2.71–72. A proper modification obtained by restricting a blow-up -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}
variable {c : S ⟶ R} {b : L ⟶ T} {q : L ⟶ S}

theorem restrict_blowup (a : Over π I.support) (d : BlowsUp I π)
    (hc : ClosedEmbedding.Presentation c) (e : range c.val.base = W)
    (h : IsComplexSpace S) (hr : Reduced S) (hw : AnalyticSubset R W)
    (hd : Dense (c.val.base ⁻¹' I.supportᶜ)) :
    let K := vanishing T (strict π I.support W)
    ∃ q : K.object ⟶ S, q ≫ c = K.inclusionMap ≫ π ∧
      Over q (c.val.base ⁻¹' I.support) ∧ BlowsUp (extendIdeal c I) q := by
  intro K
  obtain ⟨he,hk,kr⟩ := strict_reduced π a.source a.analytic hw
  have eq : range K.inclusionMap.val.base = strict π I.support W :=
    K.inclusion_range.trans he
  have sub : range (K.inclusionMap ≫ π).val.base ⊆ W := by
    rintro _ ⟨z,rfl⟩
    exact strict_subset π _ (analytic_closed hw) (eq.le ⟨z,rfl⟩)
  obtain ⟨q,hq,_⟩ := through hc e hk kr _ sub
  have b := strict_blowup a d hc e h hr hw K.presentation eq hk kr hq
  refine ⟨q,hq,?_,b⟩
  rw [← extend_support]
  apply over_of_blowup b hr kr
  · rw [extend_support]
    exact analytic_preimage a.analytic c
  · rw [extend_support]
    exact hd
  exact proper_on hc K.presentation hq a.proper

theorem restrict_center (a : Over π E) (d : BlowsUp (vanishing R E) π)
    (hc : ClosedEmbedding.Presentation c) (e : range c.val.base = W)
    (h : IsComplexSpace S) (hr : Reduced S) (hw : AnalyticSubset R W)
    (he : E ⊆ W) (hd : Dense (c.val.base ⁻¹' Eᶜ)) :
    let K := vanishing T (strict π E W)
    ∃ q : K.object ⟶ S, q ≫ c = K.inclusionMap ≫ π ∧
      Over q (c.val.base ⁻¹' E) ∧ BlowsUp (vanishing S (c.val.base ⁻¹' E)) q := by
  have es := support_vanishing a.analytic
  have ht := restrict_blowup (π := π) (I := vanishing R E) (by rwa [es]) d
    hc e h hr hw (by rwa [es])
  rw [es,closed_center hc (he.trans e.ge)] at ht
  exact ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
