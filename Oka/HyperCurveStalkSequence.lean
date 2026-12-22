module

public import Oka.HyperClosedExchange
public import Oka.HyperCurveWindow
public import Oka.HyperLinearWindow
public import Oka.AnalyticSpaceBaseCurveDimension

/-! The stalk four maps, with fixed source and target types for the restriction and connecting maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 68000
open BaseChange ComplexStalk StalkModule
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable [SecondCountableTopology Y] {B : Functions Y}
variable (c : Curve.Coordinate B)
variable {W X : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ ofReduced c.atlas}
variable {y : ofReduced c.atlas} (s : IsPullback j g f (pointIn y))
open Hyper.Exchange
open scoped Topology
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Projection.pull_additive Projection.image_additive
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable (r : ∀ i, Parameter.Regular f.lift (K.obj.X i) (c.parameter y))

theorem stalk_pair {Z : Type} [TopologicalSpace Z] {R : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
    (d : ℂ →+* Coeff R ⊤) (z : Z) {A N L : SheafOfModules.{0} R}
    {a : A ⟶ N} {b : N ⟶ L} (t : Horseshoe.ExactPair a b) :
    Function.Exact (morph d z a) (morph d z b) :=
  ComplexStalk.exact d z t.exact

abbrev curveArrow (n : ℤ) := morph pt.scalars star (hyperChange s K n)

def curveResStalk (n : ℤ) :
    G c.atlas.scalars (originalGroup f K n) y →ₗ[ℂ]
      G c.atlas.scalars (originalGroup f (vertical j K) n) y :=
  morph c.atlas.scalars y (curveResMap c (f := f) (j := j) K n)

def curveConnecting (n : ℤ) :
    G c.atlas.scalars (originalGroup f (vertical j K) n) y →ₗ[ℂ]
      G c.atlas.scalars (originalGroup f K (n+1)) y :=
  morph c.atlas.scalars y (curveDelta c s K r n)

include s r in
theorem curve_stalk_left (n : ℤ) : Function.Exact (Curve.mult c (originalGroup f K n) y)
    (curveResStalk c (f := f) (j := j) (y := y) K n) :=
  stalk_pair c.atlas.scalars y (curve_partial c s K r n)

theorem curve_stalk_middle (n : ℤ) :
    Function.Exact (curveResStalk c (f := f) (j := j) (y := y) K n) (curveConnecting c s K r n) :=
  stalk_pair c.atlas.scalars y (curve_right c s K r n)

theorem curve_stalk_right (n : ℤ) :
    Function.Exact (curveConnecting c s K r n) (Curve.mult c (originalGroup f K (n+1)) y) :=
  stalk_pair c.atlas.scalars y (curve_next c s K r n)

theorem curve_stalk_factor (n : ℤ) (x : G c.atlas.scalars (originalGroup f K n) y) :
    closedExchange s K (pt_closed _) star n (curveResStalk c (f := f) (j := j) (y := y) K n x) =
      curveArrow c s K n (unitLinear (pointIn y) star (originalGroup f K n) x) :=
  closedExchange_apply s (pt_closed _) K star n x
end Oka.Grauert.AnalyticSpace.Cohomology
