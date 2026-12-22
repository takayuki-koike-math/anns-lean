module

public import ANNS.ChapterIII.StrictSubspaceTopology

/-! # ANNS III.2.71–72. The universal property on arbitrary reduced closed presentations -/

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

theorem strict_universal (a : Over π I.support) (d : BlowsUp I π)
    (hc : ClosedEmbedding.Presentation c) (e : range c.val.base = W)
    (h : IsComplexSpace S) (hr : Reduced S) (hw : AnalyticSubset R W)
    (hb : ClosedEmbedding.Presentation b) (eb : range b.val.base = strict π I.support W)
    (eq : q ≫ c = b ≫ π)
    {C : LocRingSpC} (f : C ⟶ S) (k : IsComplexSpace C)
    (hi : Modules.Invertible (extendIdeal f (extendIdeal c I)).asModule) :
    ∃! u : C ⟶ L, u ≫ q = f := by
  rw [← extend_comp] at hi
  have := hc.mono
  have := hb.mono
  have ht : (vanishing R W).Vanishes (f ≫ c) :=
    fun U s hs => ClosedEmbedding.kills_comp f U s (vanish_image h hr c e.le U s hs)
  obtain ⟨u,hu,hu'⟩ := d.universal (f ≫ c) k hi
  have hv := strict_vanish a hw u k (by rwa [hu]) (by rwa [hu])
  obtain ⟨v,hv,_⟩ := factor_closed hb eb u hv
  refine ⟨v,?_,?_⟩
  · apply (cancel_mono c).mp
    rw [Category.assoc,eq,← Category.assoc,hv,hu]
  intro w he
  apply (cancel_mono b).mp
  rw [hv]
  apply hu'
  rw [Category.assoc,← eq,← Category.assoc,he]

theorem strict_blowup (a : Over π I.support) (d : BlowsUp I π)
    (hc : ClosedEmbedding.Presentation c) (e : range c.val.base = W)
    (h : IsComplexSpace S) (hr : Reduced S) (hw : AnalyticSubset R W)
    (hb : ClosedEmbedding.Presentation b) (eb : range b.val.base = strict π I.support W)
    (k : IsComplexSpace L) (kr : Reduced L) (eq : q ≫ c = b ≫ π) :
    BlowsUp (extendIdeal c I) q := by
  refine ⟨k,h,?_,fun f t => strict_universal a d hc e h hr hw hb eb eq f t⟩
  rw [← extend_comp,eq,extend_comp]
  apply invertible_on_reduced b k kr d.invertible
  rw [extend_support]
  exact strict_dense hb eb

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
