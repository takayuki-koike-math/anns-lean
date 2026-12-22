module

public import ANNS.ChapterIII.StrictProductArrows

/-! # ANNS III.2.71–72. The product of two reduced models represents pairs on arbitrary analytic test spaces -/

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

variable (a : Grauert.Atlas A) (b : Grauert.Atlas B)

abbrev rawSpace := OkaSpace.object (ReducedProduct.space a b)

abbrev rawLeft := OkaSpace.map (ReducedProduct.left a b)

abbrev rawRight := OkaSpace.map (ReducedProduct.right a b)

def rawPair (h : IsComplexSpace S)
    (f : S ⟶ OkaSpace.object (ofReduced a)) (g : S ⟶ OkaSpace.object (ofReduced b)) :
    S ⟶ rawSpace a b :=
  OkaSpace.map (ReducedProduct.pair a b (arrow h a f) (arrow h b g))

theorem rawUniversal (h : IsComplexSpace S)
    (f : S ⟶ OkaSpace.object (ofReduced a)) (g : S ⟶ OkaSpace.object (ofReduced b)) :
    ∃! p : S ⟶ rawSpace a b, p ≫ rawLeft a b = f ∧ p ≫ rawRight a b = g := by
  refine ⟨rawPair a b h f g,⟨?_,?_⟩,?_⟩
  · exact congrArg OkaSpace.map (ReducedProduct.pair_left a b (arrow h a f) (arrow h b g))
  · exact congrArg OkaSpace.map (ReducedProduct.pair_right a b (arrow h a f) (arrow h b g))
  rintro p ⟨e,e'⟩
  let i := arrow h (Oka.Grauert.Cartesian.atlas a b) p
  have hx : i ≫ ReducedProduct.left a b = arrow h a f := faithful e
  have hy : i ≫ ReducedProduct.right a b = arrow h b g := faithful e'
  exact congrArg OkaSpace.map (ReducedProduct.unique a b _ _ i hx hy)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
