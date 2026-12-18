module

public import Oka.ProjectiveFamilyProjection
public import Oka.ProjectiveFamilyExample
public import Oka.AnalyticSpaceReduced
public import Oka.AnalyticSpaceSplitStein

/-! A Stein projection with infinite projective fibres. Split extensions along the marked-point ideals give an explicit infinite family of Stein factorizations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
open AnalyticSpace


abbrev totalSpace := ofReduced totalAtlas
abbrev lineSpace := ofReduced plane.atlas
abbrev sphereSpace := ofReduced sphere_atlas

def project : totalSpace ⟶ lineSpace := ofMap totalAtlas plane.atlas projection

theorem stein : SteinProjection project :=
  ⟨proper,(Evaluated.iso_iff _).mpr direct_sections⟩

def sectionAt (x : Sphere) : lineSpace ⟶ totalSpace :=
  ofMap plane.atlas totalAtlas (horizontalMap x)

theorem section_project (x : Sphere) : sectionAt x ≫ project = 𝟙 _ :=
  reduced_ext (fun _ => rfl)

def atBase (b : Base) : sphereSpace ⟶ totalSpace :=
  ofMap sphere_atlas totalAtlas (sliceMap b)

theorem marked (b : Base) (D : Set Sphere) (hd : D.Finite) : Coherent totalSpace.R (J b D) :=
  coherent_J b D hd

abbrev thickSpace (b : Base) (D : Set Sphere) (hd : D.Finite) :=
  Split.space (X := totalSpace) (M := J b D) (marked b D hd)

def thickMap (b : Base) (D : Set Sphere) (hd : D.Finite) : thickSpace b D hd ⟶ lineSpace :=
  Split.proj (X := totalSpace) (marked b D hd) ≫ project

abbrev directIdeal (b : Base) (D : Set Sphere) := push project.lift.σ (J b D)

theorem ideal_coherent (b : Base) (D : Set Sphere) (hd : D.Finite) :
    Coherent lineSpace.R (directIdeal b D) :=
  Split.direct_coherent (marked b D hd) project stein.proper

abbrev middleSpace (b : Base) (D : Set Sphere) (hd : D.Finite) :=
  Split.space (X := lineSpace) (ideal_coherent b D hd)

def firstMapThick (b : Base) (D : Set Sphere) (hd : D.Finite) :
    thickSpace b D hd ⟶ middleSpace b D hd :=
  Split.first (marked b D hd) project stein.proper

def lastMapThick (b : Base) (D : Set Sphere) (hd : D.Finite) :
    middleSpace b D hd ⟶ lineSpace :=
  Split.proj (X := lineSpace) (ideal_coherent b D hd)

theorem marked_factorization (b : Base) (D : Set Sphere) (hd : D.Finite) :
    IsSteinFactorization (thickMap b D hd) (firstMapThick b D hd) (lastMapThick b D hd) :=
  Split.factorization (marked b D hd) project stein

theorem infinite_marked (b : Base) (D : Set Sphere) (hd : D.Finite) (p : Base) :
    (Fiber (thickMap b D hd).base p).Infinite := infinite p
end Oka.Grauert.ProjectiveFamily
