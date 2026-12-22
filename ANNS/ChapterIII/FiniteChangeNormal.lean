module

public import ANNS.ChapterIII.FiniteChangeArrow

/-! # ANNS III.2.71–72. A modification is an isomorphism above any normal open with finite fibres -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange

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

open Oka.Grauert (onOpen)
open Normalization (modelFunctions modelAtlas)

open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
open Oka.Grauert.Normalize
open Normalization (NormalPoint normal_point_iff)
variable (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexSpace T) (r : Reduced T)
    (π : T ⟶ R)

theorem restricted_iso (a : IsModification (reducedMap h hr k r π))
    (U : Opens R.space) (hn : ∀ x ∈ U, NormalPoint R x)
    (hf : ∀ x ∈ U, (π.val.base ⁻¹' {x}).Finite) : IsIso (restriction h hr k r π U) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := remark_2_30 h
  let _ := k.hausdorff
  let _ := k.countable
  let _ := remark_2_30 k
  let _ := OkaSpace.native_identity h hr U
  let _ := OkaSpace.native_identity k r (aboveOpen π U)
  have co := a.chart (U := U) (fun x hx => (normal_point_iff h hr x).mp (hn x hx)) hf
  have hs : Function.Surjective (Locality.part (FiniteDimension.base π) U) := by
    intro x
    obtain ⟨y,hy⟩ := a.onto x.val
    exact ⟨⟨y,show FiniteDimension.base π y ∈ U by rw [hy]; exact x.property⟩,Subtype.ext hy⟩
  let e := (Equiv.ofBijective _ ⟨co.emb.injective,hs⟩).toHomeomorphOfContinuousOpen
    co.emb.continuous co.emb.isOpenMap
  have t (w : aboveOpen π U) : (restriction h hr k r π U).base w = e w :=
    restricted_base h hr k r π U w
  have invmap : Grauert.Map (onOpen (modelFunctions h hr) U)
      (onOpen (modelFunctions k r) (aboveOpen π U)) (SteinFactor.hom e.symm) := by
    apply ofHol
    intro x f hx
    exact chart_pull (k := SteinFactor.hom e.symm)
      (SteinFactor.chart_inverse (e := e) co) hx
  apply OkaSpace.iso_base (f := restriction h hr k r π U) invmap
  · intro w
    exact (congrArg e.symm (t w)).trans (e.symm_apply_apply w)
  · intro x
    exact (t (e.symm x)).trans (e.apply_symm_apply x)

theorem over_open (a : IsModification (reducedMap h hr k r π))
    (U : Opens R.space) (hn : ∀ x ∈ U, NormalPoint R x)
    (hf : ∀ x ∈ U, (π.val.base ⁻¹' {x}).Finite) :
    Normalization.IsomorphismOver π U := by
  let _ := restricted_iso h hr k r π a U hn hf
  refine ⟨OkaSpace.functor.mapIso (asIso (restriction h hr k r π U)),?_⟩
  exact congrArg OkaSpace.map
    (OpenPart.lift_comp (X := OkaSpace.reduced h hr)
      (Y := OpenPart.space (X := OkaSpace.reduced k r) (aboveOpen π U)) U
      (OpenPart.inclusion (X := OkaSpace.reduced k r) (aboveOpen π U) ≫ arrow h hr k r π)
      (fun w => w.property))

theorem of_over {π : T ⟶ R} (a : Over π A) (U : Opens R.space)
    (hn : ∀ x ∈ U, NormalPoint R x) (hf : ∀ x ∈ U, (π.val.base ⁻¹' {x}).Finite) :
    Normalization.IsomorphismOver π U :=
  over_open _ _ _ _ π (modification a) U hn hf

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange
