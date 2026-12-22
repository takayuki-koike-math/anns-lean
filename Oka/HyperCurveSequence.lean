module

public import Oka.HyperAnalyticScalar
public import Oka.HyperFiniteExchange
public import Oka.HyperTriangleSequence
public import Oka.AnalyticSpaceImmersionParameter

/-! The cochain short exact sequence and the actual long sequence of hyperdirect images for a regular parameter on the base curve. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 114000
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

include s in
theorem curve_zero : multiplyTerms f K (c.parameter y) ≫ restrictTerms j K = 0 := by
  apply ObjectProperty.hom_ext
  ext i : 1
  exact ClosedImmersion.parameter_zero c s (K.obj.X i)

def curveSeq : ShortComplex (CochainComplex.Plus (SheafOfModules.{0} X.R)) :=
  ShortComplex.mk (multiplyTerms f K (c.parameter y)) (restrictTerms j K) (curve_zero c s K)

include r in
theorem curve_short : (forgetSeq (curveSeq c s K)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i =>
    ClosedImmersion.parameter_short c s (K.obj.X i) (r i)

def curveLong (r : ∀ i, Parameter.Regular f.lift (K.obj.X i) (c.parameter y)) :=
  longRow (Transfer.direct f.lift.σ) (curveSeq c s K) (curve_short c s K r)

theorem curve_long_exact : (curveLong c s K r).Exact :=
  long_exact _ _ _

theorem curve_long_f (n : ℤ) :
    (curveLong c s K r).f n = Parameter.times (ofReduced c.atlas).T (originalGroup f K n)
      (c.parameter y) :=
  image_multiply _ n

theorem curve_long_g (n : ℤ) :
    (curveLong c s K r).g n = (directCoh f.lift.σ n).map (restrictTerms j K) := rfl
end Oka.Grauert.AnalyticSpace.Cohomology
