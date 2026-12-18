module

public import Oka.HyperGenericBound
public import Oka.HyperCurveFlat
public import Oka.NormalizeNormalDomain

/-! Frequent upper bound along a smooth curve at a single relatively flat fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 91900
open BaseChange ComplexStalk StalkModule
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable [SecondCountableTopology Y] {B : Functions Y}
variable (c : Curve.Coordinate B)
variable {W X : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ ofReduced c.atlas}
variable {y : ofReduced c.atlas} (s : IsPullback j g f (pointIn y))
open Hyper.Exchange ResidueRank FibreMap
open scoped Topology
attribute [local instance] DerivedSections.additive
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Projection.pull_additive Projection.image_additive
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable (r : ∀ i, Parameter.Regular f.lift (K.obj.X i) (c.parameter y))
variable (p : ∀ i, ProperSupport f.base (K.obj.X i)) (l : ∀ i, Coherent X.R (K.obj.X i))
open RegularSequence
variable (a : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)

include p l a in
theorem curve_frequent (q : (𝓝[≠] y).NeBot) (n : ℤ) :
    ∃ᶠ z in 𝓝[≠] y, fibreSize f K z n ≤ fibreSize f K y n :=
  (frequent_fibre_bound p l (fun w => Normalize.reduced_stalk B w) q n).mono
    fun _ h => h.trans (curve_flat_bound c K p l a n)
end Oka.Grauert.AnalyticSpace.Cohomology
