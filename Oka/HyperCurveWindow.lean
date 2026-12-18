module

public import Oka.HyperCurveSequence
public import Oka.DerivedWindow

/-! A five-term parameter window and its short exact quotient-to-annihilator sequence of sheaves in any integer degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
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
open Horseshoe

theorem pair_of_arrows {C : Type*} [Category* C] [Abelian C] {A D E : C}
    {v : A ⟶ D} {w : D ⟶ E} (h : (ComposableArrows.mk₂ v w).Exact) : ExactPair v w :=
  ⟨(h.sc 0).zero,h.exact 0⟩

abbrev curveResMap (n : ℤ) :=
  (directCoh f.lift.σ n).map (restrictTerms j K)

abbrev curveDelta (n : ℤ) := (curveLong c s K r).δ n (n+1) rfl

abbrev paramAct (n : ℤ) :=
  Parameter.times (ofReduced c.atlas).T (originalGroup f K n) (c.parameter y)

include s r in
theorem curve_partial (n : ℤ) :
    ExactPair (paramAct c (f := f) (y := y) K n) (curveResMap c (f := f) (j := j) K n) := by
  have t := (curve_long_exact c s K r).middle n
  rw [curve_long_f] at t
  exact pair_of_arrows t

theorem curve_right (n : ℤ) :
    ExactPair (curveResMap c (f := f) (j := j) K n) (curveDelta c s K r n) :=
  pair_of_arrows ((curve_long_exact c s K r).right n (n+1) rfl)

theorem curve_next (n : ℤ) :
    ExactPair (curveDelta c s K r n) (paramAct c (f := f) (y := y) K (n+1)) := by
  have t := (curve_long_exact c s K r).left n (n+1) rfl
  rw [curve_long_f] at t
  exact pair_of_arrows t

abbrev parameterWindow (n : ℤ) :=
  ExactPair.window (curve_partial c s K r n) (curve_right c s K r n) (curve_next c s K r n)

theorem parameter_exact (n : ℤ) : (parameterWindow c s K r n).ShortExact :=
  ExactPair.shortExact (curve_partial c s K r n) (curve_right c s K r n) (curve_next c s K r n)

theorem parameter_iso (n : ℤ) :
    IsIso (parameterWindow c s K r n).f ↔ Mono (paramAct c (f := f) (y := y) K (n+1)) :=
  ExactPair.comparison_iff (curve_partial c s K r n) (curve_right c s K r n) (curve_next c s K r n)
end Oka.Grauert.AnalyticSpace.Cohomology
