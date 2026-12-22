module

public import ANNS.ChapterIII.StrictProductProper
public import ANNS.ChapterIII.OkaProperRange
public import ANNS.ChapterIII.ClosedStalkCriterion
public import ANNS.ChapterIII.PointLiftUniversal

/-! # ANNS III.2.71–72. Sections and graphs as closed analytic embeddings -/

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
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

theorem section_presentation (k : IsComplexSpace T) (i : R ⟶ T) (r : T ⟶ R)
    (e : i ≫ r = 𝟙 R) : ClosedEmbedding.Presentation i := by
  apply ClosedCriterion.presentation
  · let _ := k.hausdorff
    have he : Function.LeftInverse (r.val.base : T.space → R.space)
        (i.val.base : R.space → T.space) :=
      fun z => congrArg (fun a : R ⟶ R => a.val.base z) e
    exact Function.LeftInverse.isClosedEmbedding (X := T.space) (Y := R.space)
      he r.val.base.hom.continuous i.val.base.hom.continuous
  intro x
  have h : Function.Surjective (Pullback.sharp (i ≫ r) x) := by
    rw [e]
    let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
    exact (openStalk (𝟙 R) x).surjective
  rw [sharp_comp] at h
  exact Function.Surjective.of_comp (g := Pullback.sharp r (i.val.base x)) h

def Data.graph (h : IsComplexSpace R) (f : R ⟶ T) : R ⟶ P.obj :=
  P.pair h (𝟙 R) f

@[simp] theorem Data.graph_left (h : IsComplexSpace R) (f : R ⟶ T) :
    P.graph h f ≫ P.left = 𝟙 R :=
  P.pair_left _ _ _

@[simp] theorem Data.graph_right (h : IsComplexSpace R) (f : R ⟶ T) :
    P.graph h f ≫ P.right = f :=
  P.pair_right _ _ _

theorem Data.closed (h : IsComplexSpace R) (f : R ⟶ T) :
    ClosedEmbedding.Presentation (P.graph h f) :=
  section_presentation P.complex _ P.left (P.graph_left h f)

theorem Data.analytic (h : IsComplexSpace R) (f : R ⟶ T) :
    AnalyticSubset P.obj (range (P.graph h f).val.base) :=
  analytic_proper_range _ h P.complex (P.closed h f).closed.isProperMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
