module

public import ANNS.ChapterIII.StrictTestModification

/-! # ANNS III.2.71–72. An arbitrary reduced presentation of an analytic subspace -/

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

theorem vanish_image (h : IsComplexSpace T) (hr : Reduced T) (f : T ⟶ R)
    (he : range f.val.base ⊆ W) : (vanishing R W).Vanishes f := by
  intro U s hs
  apply ReducedFunctions.ext h hr
  intro p
  rw [map_zero,LocRingSpC.remark_3_95]
  exact (vanishing_iff _).mp hs _ (he ⟨p.val,rfl⟩)

theorem factor_closed (hc : ClosedEmbedding.Presentation c) (he : range c.val.base = W)
    (f : T ⟶ R) (ha : (vanishing R W).Vanishes f) : ∃! p : T ⟶ S, p ≫ c = f := by
  apply hc.factor
  intro U s hs
  apply ha
  apply (vanishing_iff _).mpr
  rintro ⟨x,hx⟩ hw
  obtain ⟨y,rfl⟩ := he.ge hw
  let p : (Opens.map c.val.base).obj U := ⟨y,hx⟩
  exact (LocRingSpC.remark_3_95 c p s).symm.trans
    ((congrArg (S.value p) hs).trans (map_zero _))

theorem through (hc : ClosedEmbedding.Presentation c) (he : range c.val.base = W)
    (h : IsComplexSpace T) (hr : Reduced T) (f : T ⟶ R) (ha : range f.val.base ⊆ W) :
    ∃! p : T ⟶ S, p ≫ c = f :=
  factor_closed hc he f (vanish_image h hr _ ha)

theorem closed_center (hc : ClosedEmbedding.Presentation c) (he : E ⊆ range c.val.base) :
    extendIdeal c (vanishing R E) = vanishing S (c.val.base ⁻¹' E) := by
  apply DefiningIdeal.ext_stalk
  intro z
  rw [extended_stalk]
  exact vanishing_map c hc.closed.isEmbedding (fun _ => Iff.rfl)
    z (Eventually.of_forall fun _ h => he h) (ClosedEmbedding.surjective hc z)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
