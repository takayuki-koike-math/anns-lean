module

public import Oka.HyperCurveComparison
public import Oka.HyperSpecialTransport

/-! Specialization to actual hypercohomology on the fibre. The next parameter kernel is the obstruction group. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 113000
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

def specialObstruction (r : ∀ i, Parameter.Regular f.lift (K.obj.X i) (c.parameter y)) (n : ℤ) :
    fibreGroup f K y n →ₗ[ℂ] (Curve.mult c (originalGroup f K (n+1)) y).ker :=
  boundaryAt f K y n (curveObstruction c (FibreProduct.canonical f (pointIn y)) K r n)

theorem curve_special_exact (n : ℤ) :
    ShortLinear (hyperSpecialize f y K n).hom (specialObstruction c K r n) :=
  specialization_short f K y n (curveObstruction c (FibreProduct.canonical f (pointIn y)) K r n)
    (curve_short_linear c (FibreProduct.canonical f (pointIn y)) K r n)

include r in
theorem curve_special_mono (n : ℤ) : Mono (hyperSpecialize f y K n) :=
  (ModuleCat.mono_iff_injective _).mpr (curve_special_exact c K r n).inj

include r in
theorem curve_special_iff (n : ℤ) :
    IsIso (hyperSpecialize f y K n) ↔ Function.Injective (Curve.mult c (originalGroup f K (n+1)) y) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (curve_special_exact c K r n).bijective_iff.trans
    (Submodule.subsingleton_iff_eq_bot.trans LinearMap.ker_eq_bot)
end Oka.Grauert.AnalyticSpace.Cohomology
