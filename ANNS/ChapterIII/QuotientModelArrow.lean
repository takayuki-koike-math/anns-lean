module

public import ANNS.ChapterIII.QuotientModelAtlas
public import ANNS.ChapterIII.OkaModelValues

/-! # Converting maps of reduced models to ANNS morphisms. -/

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

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

/-- The ANNS morphism representing a map from a reduced object. -/
theorem toTarget (h : IsComplexSpace R) (hr : Reduced R) (b : Oka.Grauert.Atlas B)
    (f : TopCat.of R.space ⟶ TopCat.of Y)
    (t : Oka.Grauert.Map (ReducedFunctions.functions h hr) B f) :
    ∃ p : R ⟶ object (ofReduced b), ∀ x : R.space,p.val.base x = f x := by
  let S := reduced h hr
  have hi : IsIso (redMap S) := red_identity h hr
  let D := object (ofReduced b)
  let a := complex (ofReduced b)
  have u : Oka.Grauert.Map (ReducedFunctions.functions h hr)
      (ReducedFunctions.functions a (reduced_model b)) f := by
    rw [recover_functions]
    exact t
  let v := fromModel a (reduced_model b) S.atlas u
  refine ⟨OkaSpace.map (inv (redMap S) ≫ v),fun x => ?_⟩
  have hh : (inv (redMap S)).base x = x := congrArg (fun w : S ⟶ S => w.base x)
    (IsIso.inv_hom_id (redMap S))
  exact congrArg f hh

theorem fromOpen (h : IsComplexSpace R) (hr : Reduced R) (b : Oka.Grauert.Atlas B)
    (f : TopCat.of (↥V) ⟶ TopCat.of R.space)
    (t : Oka.Grauert.Map (onOpen B V) (ReducedFunctions.functions h hr) f) :
    ∃ p : (object (ofReduced b)).restrict V ⟶ R, ∀ x : V,p.val.base x = f x := by
  let S := OpenPart.space (X:=ofReduced b) V
  have hi : IsIso (redMap S) := open_identity b V
  let v := fromModel h hr S.atlas t
  refine ⟨OkaSpace.map (inv (redMap S) ≫ v),fun x => ?_⟩
  have hh : (inv (redMap S)).base x = x := congrArg (fun w : S ⟶ S => w.base x)
    (IsIso.inv_hom_id (redMap S))
  exact congrArg f hh

end ANNS.ChapterIII.SteinCover.QuotientModel
