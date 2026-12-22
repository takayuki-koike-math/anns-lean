module

public import ANNS.ChapterIII.StrictProductUniversal

/-! # ANNS III.2.71–72. Existence of analytic products with the ANNS projections and the product topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
open Oka.Transfer (pre)
variable {R T S L : LocRingSpC}
variable {X Y : Oka.Grauert.AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    [T2Space U] [LocallyCompactSpace U] [SecondCountableTopology U]
    [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
    {A : Oka.Stein.Functions U} {B : Oka.Stein.Functions V}

/-- The product of reduced spaces in the category of complex spaces.
The incoming arrows are allowed to have an arbitrary complex source. -/
structure Data (R T : LocRingSpC) where
  obj : LocRingSpC
  complex : IsComplexSpace obj
  reduced : Reduced obj
  left : obj ⟶ R
  right : obj ⟶ T
  embedding : Topology.IsClosedEmbedding
    ((fun p : obj.space => (left.val.base p,right.val.base p)) : obj.space → R.space × T.space)
  onto : Function.Surjective
    ((fun p : obj.space => (left.val.base p,right.val.base p)) : obj.space → R.space × T.space)
  universal : ∀ {S : LocRingSpC}, IsComplexSpace S → ∀ (f : S ⟶ R) (g : S ⟶ T),
    ∃! p : S ⟶ obj, p ≫ left = f ∧ p ≫ right = g


theorem change {a : Grauert.Atlas A} {b : Grauert.Atlas B}
    (i : OkaSpace.object (ofReduced a) ≅ R) (j : OkaSpace.object (ofReduced b) ≅ T)
    (h : IsComplexSpace S) (f : S ⟶ R) (g : S ⟶ T) :
    ∃! p : S ⟶ rawSpace a b, p ≫ rawLeft a b ≫ i.hom = f ∧ p ≫ rawRight a b ≫ j.hom = g := by
  obtain ⟨p,⟨hp,hq⟩,hu⟩ := rawUniversal a b h (f ≫ i.inv) (g ≫ j.inv)
  refine ⟨p,⟨by rw [← Category.assoc,hp]; simp,by rw [← Category.assoc,hq]; simp⟩,?_⟩
  rintro z ⟨ha,hb⟩
  apply hu
  rw [← ha,← hb]
  simp

/-- No common embedding of the two factors is required. -/
theorem exists_data (h : IsComplexSpace R) (hr : Reduced R)
    (k : IsComplexSpace T) (rt : Reduced T) : Nonempty (Data R T) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := remark_2_30 h
  let _ := k.hausdorff
  let _ := k.countable
  let _ := remark_2_30 k
  let a := ReducedFunctions.atlas h hr
  let b := ReducedFunctions.atlas k rt
  let _ := OkaSpace.red_identity h hr
  let _ := OkaSpace.red_identity k rt
  let i : OkaSpace.object (ofReduced a) ≅ R :=
    OkaSpace.functor.mapIso (asIso (redMap (OkaSpace.reduced h hr)))
  let j : OkaSpace.object (ofReduced b) ≅ T :=
    OkaSpace.functor.mapIso (asIso (redMap (OkaSpace.reduced k rt)))
  refine ⟨rawSpace a b,OkaSpace.complex _,OkaSpace.reduced_model _,
    rawLeft a b ≫ i.hom,rawRight a b ≫ j.hom,?_,?_,change i j⟩
  · exact Topology.IsClosedEmbedding.id (X := R.space × T.space)
  exact Function.surjective_id (α := R.space × T.space)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
