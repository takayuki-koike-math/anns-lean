module

public import ANNS.ChapterIII.FiniteChangeModification

/-! # ANNS III.2.71–72. Retaining the original ANNS morphism on reduced analytic spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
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
open Oka.Grauert.Normalize (IsModification)
open Normalization (NormalPoint normal_point_iff)
variable (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexSpace T) (r : Reduced T)
    (π : T ⟶ R)

def arrow : OkaSpace.reduced k r ⟶ OkaSpace.reduced h hr :=
  ⟨FiniteDimension.base π,reducedMap h hr k r π,liftReduced (reducedMap h hr k r π),by
    change AnalyticChart.Preserves (liftReduced (reducedMap h hr k r π)) T.scalar R.scalar
    rw [← OkaSpace.reduced_scalars h hr,← OkaSpace.reduced_scalars k r]
    exact AnalyticChart.reduced (modelAtlas k r) (modelAtlas h hr) _⟩

theorem arrow_eq : OkaSpace.map (arrow h hr k r π) = π := rfl

abbrev aboveOpen (U : Opens R.space) := Oka.Transfer.pre (FiniteDimension.base π) U

def restriction (U : Opens R.space) :
    OpenPart.space (X := OkaSpace.reduced k r) (aboveOpen π U) ⟶
      OpenPart.space (X := OkaSpace.reduced h hr) U :=
  OpenPart.lift U (OpenPart.inclusion (X := OkaSpace.reduced k r) (aboveOpen π U) ≫
    arrow h hr k r π) (fun w => w.property)

theorem restricted_base (U : Opens R.space) (w : aboveOpen π U) :
    (restriction h hr k r π U).base w = Oka.Grauert.Locality.part (FiniteDimension.base π) U w :=
  OpenPart.lift_base (X := OkaSpace.reduced h hr)
    (Y := OpenPart.space (X := OkaSpace.reduced k r) (aboveOpen π U)) U
    (OpenPart.inclusion (X := OkaSpace.reduced k r) (aboveOpen π U) ≫ arrow h hr k r π)
    (fun z => z.property) w

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange
