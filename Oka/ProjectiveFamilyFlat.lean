module

public import Oka.ProjectiveFamilyTest
public import Oka.SplitExtensionRegular
public import Oka.CurveStructureFlat

/-! Both the original projection and the marked square-zero thickenings are flat over the line. All stalk rings here are the actual analytic local rings. -/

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
variable (b : Base) (D : Set Sphere) (hd : D.Finite)

theorem flat_line (x : totalSpace) :
    let _ := (project.stalkMap x).toAlgebra
    Module.Flat (lineSpace.LocalRing (project.base x)) (totalSpace.LocalRing x) :=
  flat_local plane family x (regular (π x))

theorem structure_flat (x : Total) :
    RegularSequence.FlatOver project.lift structureModule totalSpace.scalars x :=
  flat_everywhere plane family structureModule totalAtlas.scalars regular x

theorem ideal_flat (x : Total) :
    RegularSequence.FlatOver project.lift (J b D) totalSpace.scalars x :=
  flat_everywhere plane family (J b D) totalAtlas.scalars (regular_J b D) x

theorem marked_regular (p : Base) :
    Parameter.Regular (thickMap b D hd).lift (SheafOfModules.unit (thickSpace b D hd).R)
      (plane.parameter p) :=
  SplitExtension.regular (unthick A) (J b D) (coherent_J b D hd).1 (z p)
    (regular p) (regular_J b D p)

theorem marked_flat (x : thickSpace b D hd) :
    let _ := StalkRing.ring (thickSpace b D hd).T x
    let φ : lineSpace.LocalRing ((thickMap b D hd).base x) →+* (thickSpace b D hd).LocalRing x :=
      (thickMap b D hd).stalkMap x
    let _ := φ.toAlgebra
    Module.Flat (lineSpace.LocalRing ((thickMap b D hd).base x)) ((thickSpace b D hd).LocalRing x) :=
  flat_local plane (thickMap b D hd).lift x (marked_regular b D hd (π x))

theorem thick_flat (x : Total) :
    RegularSequence.FlatOver (thickMap b D hd).lift
      (SheafOfModules.unit (thickSpace b D hd).R) (thickSpace b D hd).scalars x :=
  flat_everywhere plane (thickMap b D hd).lift _ _ (marked_regular b D hd) x
end Oka.Grauert.ProjectiveFamily
