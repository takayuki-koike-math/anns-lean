module

public import Oka.CurveClosedSemicontinuity
public import Oka.FormalTransitionRank

/-! Classes extendable to all orders, and the ranks of every transition, computed over a curve. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


open FormalFibre

abbrev extending (p : Y) (n : ℕ) :=
  stableDim u M (c.parameter p) q c.atlas.scalars p n

abbrev restrictionRank (p : Y) (k n : ℕ) :=
  transitionRank u M (c.parameter p) q c.atlas.scalars p k n

abbrev restriction (p : Y) (k n : ℕ) :=
  restrictions u M (c.parameter p) q c.atlas.scalars p k n

include a h hf hM

theorem extending_formula (p : Y) (n : ℕ) :
    extending c u M q p n = n * genericNumber c u M q p + correction c u M q p n := by
  let _ := c.model.embedding.t2Space
  let _ := c.embedding.locallyCompactSpace
  let _ := c.model.embedding.secondCountableTopology
  have e := stable_dimension u M _ q c.atlas.scalars p a (c.only p) c.atlas hf hM (h p) n
  unfold reductionDim ComplexStalk.Reduction at e
  rw [mult_pow] at e
  exact e.trans (growth c (coherent c u M q a hf hM) p n).2.2

theorem obstruction_dimension (p : Y) (n : ℕ) :
    actualThick c u M q p n = extending c u M q p n + correction c u M (q+1) p n := by
  rw [actual_thick_formula c u M q a h hf hM,extending_formula c u M q a h hf hM]

theorem restriction_formula (p : Y) (k n : ℕ) :
    restrictionRank c u M q p k n + correction c u M (q+1) p k =
      extending c u M q p n + correction c u M (q+1) p (k+n) := by
  let _ := c.model.embedding.t2Space
  let _ := c.embedding.locallyCompactSpace
  let _ := c.model.embedding.secondCountableTopology
  have e := transition_rank u M _ q c.atlas.scalars p a (c.only p)
    c.atlas hf hM (h p) (by ext; rfl) k n
  rw [← stable_dimension u M _ q c.atlas.scalars p a (c.only p) c.atlas hf hM (h p)] at e
  unfold torsionDim ComplexStalk.Killed at e
  rw [mult_pow,mult_pow] at e
  exact e

omit [LocallyCompactSpace X] [SecondCountableTopology X] hf hM in
theorem comparison_complete (p : Y) :
    FibreComparison c u M q a p ↔
      Function.Bijective (change u M _ q c.atlas.scalars p a (c.only p) 1) := by
  rw [criterion u M _ q c.atlas.scalars p a (c.only p) (h p),pow_one]
  exact (comparison_equiv c u M q a h p).trans (bijective_iff c u M q a h p)

end Oka.Grauert.Curve
