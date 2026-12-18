module

public import Oka.HyperCurveDimension
public import Oka.CurveFlatParameter

/-! Flatness along just the chosen fibre suffices for the specialization sequence and the dimension formula over a curve. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 104000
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

include a

theorem regular_terms : ∀ i, Parameter.Regular f.lift (K.obj.X i) (c.parameter y) :=
  fun i => Curve.regular_of_flat_along c f.lift _ X.atlas X.scalars y (a i)

theorem curve_flat_mono (n : ℤ) : Mono (hyperSpecialize f y K n) :=
  curve_special_mono c K (regular_terms c K a) n

theorem curve_flat_iff (n : ℤ) :
    IsIso (hyperSpecialize f y K n) ↔ Function.Injective (Curve.mult c (originalGroup f K (n+1)) y) :=
  curve_special_iff c K (regular_terms c K a) n

theorem curve_flat_short (n : ℤ) :
    ShortLinear (hyperSpecialize f y K n).hom
      (specialObstruction c K (regular_terms c K a) n) :=
  curve_special_exact c K (regular_terms c K a) n

include p l

theorem curve_flat_formula (n : ℤ) :
    fibreSize f K y n = specialSource f K y n + Curve.defect c (originalGroup f K (n+1)) y :=
  curve_fibre_size c K (regular_terms c K a) p l n

theorem curve_flat_bound (n : ℤ) : specialSource f K y n ≤ fibreSize f K y n :=
  curve_fibre_bound c K (regular_terms c K a) p l n
end Oka.Grauert.AnalyticSpace.Cohomology
