module

public import Oka.RelativeFlatnessProduct
public import Oka.CoordinateMaximal
public import Oka.AnalyticSpaceCoordinatesAffine

/-! Regular parameters of complex coordinate space, including zero variables, and the projection criterion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

def affinePatch (I : Type) [Fintype I] : Coordinate.Patch (SteinFactor.O I) I :=
  ⟨Subtype.val,SteinFactor.euclidean I,isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap⟩

theorem coordinate_parameters (I : Type) [Fintype I] (p : Coordinates.space I) :
    HasParameters ((Coordinates.space I).LocalRing p) (Fintype.card I) := by
  let X := Coordinates.space I
  let c := affinePatch I
  let l := (Coordinate.params c p).map (StalkRing.global X.R p)
  have e : Ideal.ofList l = maximal X.T p := Coordinate.spans c p
  refine ⟨l,?_,Coordinate.base_regular c p,e.trans (StalkRing.maximal_eq X.T X.atlas p)⟩
  simp [l,Coordinate.params]

theorem projection (I : Type) [Fintype I] (Y : AnalyticSpace) :
    RegularFamily (ProductPatch.right (Coordinates.space I) Y) :=
  second_regular _ _ _ (coordinate_parameters I)

theorem projection_on {j : W ⟶ ProductPatch.space (Coordinates.space I) Y}
    (h : OpenImmersion j) :
    RegularFamily (j ≫ ProductPatch.right (Coordinates.space I) Y) :=
  (projection I Y).open_source h
end Oka.Grauert.AnalyticSpace.RelativeFlatness
