module

public import ANNS.ChapterIII.QuotientModelPoint

/-! # The reduced complex quotient of a surjective local homeomorphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Topology TopologicalSpace CategoryTheory Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.SteinCover.QuotientModel
open Oka.Grauert Oka.Stein Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z}
    {m : TopCat.of X ⟶ TopCat.of Y}
    {U : Opens X} {V W : Opens Y}


open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open OkaSpace Oka.Grauert.AnalyticSpace
set_option backward.defeqAttrib.useBackward true
variable {R T : LocRingSpC}

open Basis.QuotientBasis

variable {q : R.space → Y}

/-- Construction from an open quotient with a free local action.
The target need only be Hausdorff. -/
theorem exists_model [T2Space Y] (h : IsComplexSpace R) (hr : Reduced R)
    (e : IsLocalHomeomorph q) (hs : Surjective q) (a : Motion R q) :
    Nonempty (Model R q) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  have he : IsOpenQuotientMap q := ⟨hs,e.continuous,e.isOpenMap⟩
  let := he.locallyCompactSpace
  let := he.secondCountableTopology
  let m : TopCat.of R.space ⟶ TopCat.of Y := TopCat.ofHom ⟨q,e.continuous⟩
  have em : IsLocalHomeomorph m := e
  have sm : Surjective m := hs
  have d := moves h hr (m:=m) a
  have b := atlas (ReducedFunctions.atlas h hr) em sm d
  obtain ⟨p,hp⟩ := toTarget h hr b m (projection _ em.isOpenMap sm)
  exact ⟨object (ofReduced b),complex _,reduced_model b,p,Homeomorph.refl Y,hp,
    inverse_at h hr em sm d b p hp⟩

end ANNS.ChapterIII.SteinCover.QuotientModel
