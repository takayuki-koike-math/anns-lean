module

public import Oka.HyperCurveRanks
public import Oka.HyperPartialJump
public import Oka.HyperBoundedChange
public import Oka.HyperGenericBound

/-! The drop in the partial Euler sum on a curve is exactly the defect that obstructs specialization in that degree. No condition on the family of supports is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 106000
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
variable [PreconnectedSpace Y]

include p l

omit [PreconnectedSpace Y] in
include a in
theorem curve_comparison_defect (n : ℤ) :
    IsIso (hyperSpecialize f y K n) ↔ curveExcess c f K y n = 0 :=
  (curve_flat_iff c K a n).trans (Curve.defect_eq_zero_iff c (original_coherent f K p l _) y).symm

omit [K.obj.IsStrictlyGE d₀] in
theorem curve_generic_partial (q : (𝓝[≠] y).NeBot) (n : ℤ) :
    ∃ᶠ z in 𝓝[≠] y, fibrePartial f K d₀ n z = partialEuler d₀ n (curveRank c f K y) := by
  obtain ⟨_,_,d,e,_⟩ := generic_below p l (fun w => Normalize.reduced_stalk B w) (n+1)
  refine (dense_punctured q d).mono ?_
  intro z w
  rw [curve_constant c K p l y z]
  exact partial_congr fun i h =>
    (Curve.rank_of_near c (e z w i (by have := h.2; omega))).symm

include a in
theorem curve_partial_drop (q : (𝓝[≠] y).NeBot) (n : ℤ) :
    ∃ᶠ z in 𝓝[≠] y, fibrePartial f K d₀ n y =
      fibrePartial f K d₀ n z + (curveExcess c f K y n : ℤ) := by
  refine (curve_generic_partial c K p l d₀ q n).mono ?_
  intro z h
  rw [h]
  exact curve_partial_balance c K p l a d₀ n
end Oka.Grauert.AnalyticSpace.Cohomology
