module

public import Oka.HyperCurveStalkSequence

/-! The true hypercohomology comparison on a fibre over a curve is injective, with explicit obstruction the next parameter kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 108000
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

abbrev curveObstruction (n : ℤ) :=
  windowBoundary (closedExchange s K (pt_closed _) star n)
    (curve_stalk_right c s K r n)

theorem curve_short_linear (n : ℤ) :
    ShortLinear (curveArrow c s K n) (curveObstruction c s K r n) :=
  linear_window (u := curveArrow c s K n) (closedExchange s K (pt_closed _) star n)
    (curve_stalk_left c s K r n)
    (curve_stalk_middle c s K r n)
    (curve_stalk_right c s K r n)
    (unit_onto (pointIn y) star (originalGroup f K n) ((pt_closed _).onto _))
    (curve_unit c (k := pointIn y) star (originalGroup f K n)) (curve_stalk_factor c s K n)

include r in
theorem curve_change_mono (n : ℤ) : Mono (hyperChange s K n) :=
  (point_monic _ star).mpr (curve_short_linear c s K r n).inj

include r in
theorem curve_change_iff (n : ℤ) :
    IsIso (hyperChange s K n) ↔ Function.Injective (Curve.mult c (originalGroup f K (n+1)) y) := by
  have b : IsIso (hyperChange s K n) ↔ Function.Bijective (curveArrow c s K n) := by
    have := curve_change_mono c s K r n
    constructor
    · intro i
      exact ⟨(curve_short_linear c s K r n).inj,(point_epic _ star).mp inferInstance⟩
    intro a
    have := (point_epic (hyperChange s K n) star).mpr a.2
    exact isIso_of_mono_of_epi _
  rw [b,(curve_short_linear c s K r n).bijective_iff]
  exact Submodule.subsingleton_iff_eq_bot.trans LinearMap.ker_eq_bot
end Oka.Grauert.AnalyticSpace.Cohomology
