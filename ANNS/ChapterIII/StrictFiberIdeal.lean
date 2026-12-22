module

public import ANNS.ChapterIII.StrictFiberQuotient

/-! # ANNS III.2.71–72. The inverse image of a reduced analytic subset by projection is reduced -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

theorem reduced_support (h : IsComplexSpace T) (hj : LocallyFinitelyGenerated J.asModule)
    (hr : Reduced J.object) : J = vanishing T J.support := by
  rw [nullstellensatz h J hj]
  apply DefiningIdeal.ext_stalk
  intro p
  rw [radical_stalk]
  by_cases hp : p ∈ J.support
  · exact ((J.reduced_iff.mp hr ⟨p,hp⟩).radical).symm
  rw [J.off_support hp,Ideal.radical_top]

theorem Data.reduced_fiber (Q : Data R J.object) (hj : LocallyFinitelyGenerated J.asModule) :
    Reduced (extendIdeal P.right J).object := by
  obtain ⟨e,_⟩ := P.fiber_iso Q hj
  let _ := iso_open e
  exact ReducedFunctions.reduced_open e.hom Q.reduced

variable {W : Set T.space}

theorem Data.fiber_ideal (h : IsComplexSpace R) (hr : Reduced R)
    (k : IsComplexSpace T) (hw : AnalyticSubset T W) :
    extendIdeal P.right (vanishing T W) = vanishing P.obj (P.right.val.base ⁻¹' W) := by
  obtain ⟨hs,hc,r,_⟩ := Reduction.canonical k hw
  obtain ⟨Q⟩ := exists_data h hr hc r
  have hf := finite_vanishing k hw
  have e := reduced_support P.complex (extend_finite _ hf) (P.reduced_fiber Q hf)
  rw [extend_support,hs] at e
  exact e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
