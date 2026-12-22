module

public import ANNS.ChapterIII.FiniteChangeCharts

/-! # ANNS III.2.71–72. Transport of proper modifications and of finite lifts to the Oka atlas -/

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

open Oka.Grauert.Normalize (IsModification)

theorem modification (a : Over π A) :
    IsModification (reducedMap a.target a.targetReduced a.source a.sourceReduced π) := by
  let U := outside a.analytic
  let V := above π a.analytic
  let i := inclusion T V
  have hi : LocallyRingedSpace.IsOpenImmersion (i ≫ π).val :=
    a.away.test i (fun z => z.property)
  have he : range (i ≫ π).val.base = (U : Set R.space) := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    intro hp
    obtain ⟨y,rfl⟩ := a.onto p
    exact ⟨⟨y,hp⟩,rfl⟩
  have ht : IsComplexSpace (T.restrict V) := OkaSpace.complex
    (Oka.Grauert.AnalyticSpace.OpenPart.space (X := OkaSpace.reduced a.source a.sourceReduced) V)
  have rt := ReducedFunctions.reduced_open i a.sourceReduced
  obtain ⟨d,hd,hc⟩ := on_range i a.source a.sourceReduced ht rt V (OpenLift.incl_range T V)
  obtain ⟨e,he',hc'⟩ := on_range (i ≫ π) a.target a.targetReduced ht rt U he
  refine ⟨modelAtlas a.target a.targetReduced,modelAtlas a.source a.sourceReduced,
    a.proper,a.onto,U,a.dense,?_⟩
  have ht' : (fun z : V => e.symm (d z)) =
      ⇑(Oka.Grauert.Locality.part (FiniteDimension.base π) U) := by
    funext z
    apply Subtype.ext
    have hh := he' (e.symm (d z))
    rw [e.apply_symm_apply] at hh
    exact hh.symm.trans (congrArg π.val.base (hd z))
  rw [← ht']
  exact charts hc (Oka.Grauert.SteinFactor.chart_inverse (e := e) hc')

theorem lifted (a : Over f A) (b : Over π A) (e : u ≫ π = f)
    (hs : Function.Surjective u.val.base) :
    IsModification (reducedMap b.source b.sourceReduced a.source a.sourceReduced u) := by
  let _ := a.source.hausdorff
  let _ := a.source.countable
  let _ := remark_2_30 a.source
  let _ := b.source.hausdorff
  let _ := b.source.countable
  let _ := remark_2_30 b.source
  let _ := a.target.hausdorff
  let _ := a.target.countable
  let _ := remark_2_30 a.target
  exact ((modification a).factors (modelAtlas b.source b.sourceReduced)
    (reducedMap b.source b.sourceReduced a.source a.sourceReduced u)
    (reducedMap a.target a.targetReduced b.source b.sourceReduced π)
    (by subst f; rfl) hs).1

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange
