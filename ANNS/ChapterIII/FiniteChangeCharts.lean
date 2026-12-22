module

public import ANNS.ChapterIII.CurveLiftCompact
public import ANNS.ChapterIII.NormalizationTestOpen
public import Oka.NormalizeModificationFactors

/-! # ANNS III.2.71–72. Charts of reduced ANNS spaces and their Oka modifications -/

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

theorem charts {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {B : Oka.Stein.Functions X} {C : Oka.Stein.Functions Y} {D : Oka.Stein.Functions Z}
    {j : X → Y} {k : Y → Z} (a : Oka.Grauert.Chart B C j) (b : Oka.Grauert.Chart C D k) :
    Oka.Grauert.Chart B D (k ∘ j) where
  emb := b.emb.comp a.emb
  pull := by
    intro U V h t
    let W : Opens Y := (Opens.map (TopCat.ofHom ⟨k,b.emb.continuous⟩)).obj V
    obtain ⟨s,hs⟩ := b.pull (U := W) (V := V) (fun _ p => p) t
    obtain ⟨r,hr⟩ := a.pull (U := U) (V := W) h s
    exact ⟨r,fun x hx => (hr x hx).trans (hs ⟨j x.val,hx⟩ hx)⟩
  forward := by
    intro U r
    obtain ⟨V,s,hv,hs⟩ := a.forward U r
    obtain ⟨W,t,hw,ht⟩ := b.forward V s
    refine ⟨W,t,by rw [hw,hv,image_image]; rfl,fun x hx => ?_⟩
    have hy : j x.val ∈ V := hv.ge ⟨x.val,x.property,rfl⟩
    exact (hs x hy).trans (ht ⟨j x.val,hy⟩ hx)

theorem on_range (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (ht : IsComplexSpace T) (rt : Reduced T)
    (U : Opens R.space) (hu : range i.val.base = (U : Set R.space)) :
    ∃ e : U ≃ₜ T.space, (∀ p, i.val.base (e p) = p.val) ∧
      Oka.Grauert.Chart (onOpen (modelFunctions h hr) U) (modelFunctions ht rt) e := by
  have he : OpenLift.image i = U := SetLike.coe_injective hu
  subst U
  exact ⟨ReducedFunctions.inverse i,ReducedFunctions.inverse_val i,ReducedFunctions.open_chart i h hr ht⟩

def reducedMap (h : IsComplexSpace R) (hr : Reduced R)
    (ht : IsComplexSpace T) (rt : Reduced T) (π : T ⟶ R) :
    Oka.Grauert.Map (modelFunctions ht rt) (modelFunctions h hr) (FiniteDimension.base π) where
  ringMap := Modules.mapRing (ThickModel.ringed π)
  ev s x := LocRingSpC.remark_3_95 π x s

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange
