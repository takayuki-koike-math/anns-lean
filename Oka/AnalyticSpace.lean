module

public import Oka.AnalyticChartClosed
public import Oka.ClosedQuotientCoherent
public import Oka.GrauertProperSupport

/-! Bundled analytic spaces with local function-germ presentations, and morphisms on their full structure sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


/-- A second countable locally compact Hausdorff complex analytic space.
We specify its reduced function sheaf and atlas, coherent structure sheaf,
reduction, and a locally presented complex algebra structure. -/
structure AnalyticSpace where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [compact_neighbourhoods : LocallyCompactSpace carrier]
  [countable : SecondCountableTopology carrier]
  A : Functions carrier
  atlas : Atlas A
  R : TopCat.Sheaf RingCat.{0} (TopCat.of carrier)
  T : Thickening R A
  scalars : ℂ →+* Coeff R ⊤
  presented : AnalyticChart.Presented T scalars
  coherent : Coherent R (SheafOfModules.unit R)

namespace AnalyticSpace
instance : CoeSort AnalyticSpace Type := ⟨carrier⟩
attribute [instance] topology hausdorff compact_neighbourhoods countable

/-- Morphisms include the map on nilpotents. -/
structure Hom (X Y : AnalyticSpace) where
  base : TopCat.of X ⟶ TopCat.of Y
  hol : Grauert.Map X.A Y.A base
  lift : Layers.Lift X.T Y.T hol
  linear : Preserves lift X.scalars Y.scalars

variable {W X Y Z : AnalyticSpace}

def identity (X : AnalyticSpace) : Hom X X where
  base := 𝟙 _
  hol := Grauert.Map.id X.A
  lift := { σ := 𝟙 _, square := fun _ _ => rfl }
  linear := (preserves_iff _).mpr (fun _ => rfl)

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  hol := f.hol.comp g.hol
  lift := f.lift.comp g.lift
  linear := f.linear.comp g.linear

abbrev Hom.stalkMap (f : Hom X Y) (x : X) := pullAt f.lift x

theorem Hom.residue (f : Hom X Y) (x : X) (u : StalkRing.stalk Y.R (f.base x)) :
    StalkRing.eval X.T x (f.stalkMap x u) = StalkRing.eval Y.T (f.base x) u :=
  eval_pullAt f.lift x u

theorem Hom.scalar (f : Hom X Y) (x : X) (s : ℂ) :
    f.stalkMap x (global Y.R (f.base x) (Y.scalars s)) = global X.R x (X.scalars s) :=
  f.linear x s
end AnalyticSpace
end Oka.Grauert
