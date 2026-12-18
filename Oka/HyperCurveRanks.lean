module

public import Oka.HyperCurveIndex
public import Oka.HyperDiscBound
public import Oka.CurveFrameRank

/-! The vector of generic ranks on a connected curve and the exact excess of every partial Euler sum on a flat fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 105000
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
open Hyper.Numeric
variable (d₀ : ℤ) [K.obj.IsStrictlyGE d₀]
open CurveSelection
attribute [local instance] disc_locally_compact
variable (t : Row.ProperTerms f K.obj)

theorem disc_preconnected : PreconnectedSpace ball :=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected

include p l in
theorem curve_constant [PreconnectedSpace Y] (z w : ofReduced c.atlas) :
    curveRank c f K z = curveRank c f K w :=
  let _ : PreconnectedSpace (ofReduced c.atlas).carrier := inferInstanceAs (PreconnectedSpace Y)
  funext fun n => (curve_rank_local c K p l n).apply_eq_of_preconnectedSpace z w

include t in
theorem curve_good_size {z : ofReduced c.atlas} (e : z ∉ complexException f K) :
    curveRank c f K z = fibreSize f K z :=
  funext fun n => Curve.rank_of_near c (regular_near t e n)

include p l a in
theorem curve_partial_balance (n : ℤ) :
    partialEuler d₀ n (fibreSize f K y) =
      partialEuler d₀ n (curveRank c f K y) + (curveExcess c f K y n : ℤ) :=
  partial_balance d₀ n _ _ (curveExcess c f K y)
    (fun _ h => curve_excess_before c K p l a d₀ h)
    (fun i _ => curve_jump_formula c K p l a i)

include p l in
theorem curve_excess_iff (n : ℤ) :
    curveExcess c f K y n = 0 ↔ LocalRank.FreeNear (originalGroup f K (n+1)) y
      (curveRank c f K y (n+1)) :=
  Curve.defect_iff_free c (original_coherent f K p l _)
end Oka.Grauert.AnalyticSpace.Cohomology
