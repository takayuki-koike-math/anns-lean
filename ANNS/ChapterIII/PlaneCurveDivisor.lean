module

public import ANNS.ChapterIII.PlaneCurveZeros
public import ANNS.ChapterIII.AdjunctionReduced

/-! # ANNS Exercise III.3. The effective Cartier divisor and the chartwise ratios of its local equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}
namespace Equation
variable (f : Equation d)

def divisor := Cartier.ofFamily f.regular
theorem effective : Cartier.Effective f.divisor := Cartier.effective_family _

abbrev weil := Cartier.toWeil manifold f.divisor
theorem weil_effective : Weil.Effective f.weil :=
  (Cartier.effective_compare manifold f.divisor).mp f.effective

theorem support : Weil.support f.weil = f.locus := by
  rw [weil,divisor,Cartier.toWeil_family]
  exact Principal.support _ _

theorem regular_val (i : Ind) : LocalEquation.Regular R (f.localValue i) :=
  Cartier.regular_rep f.regular (f.germ_assoc (i:=i))

theorem defines (i : Ind) : Cartier.Defines f.divisor (liftUnit (f.regular_val i)) := by
  apply Cartier.defines_iff.mpr
  intro p
  change Cartier.cl _ (atUnit R p (liftUnit _)) = Cartier.positive (f.regular p.val)
  rw [at_lift]
  exact (Cartier.same_positive _ _).mpr (f.germ_assoc (i:=i) p).symm

theorem eq_change (a : T ≤ windows i) (b : T ≤ windows j) :
    Cartier.Twist.Eqn.change (f.defines i) (f.defines j) a b = unit a b ^ d := by
  apply holUnits_injective R T
  rw [Cartier.Twist.Eqn.ratio,lift_cut,lift_cut]
  have cancel {G : Type} [Group G] (x y z : G) (he : x = z * y) : x / y = z := by
    rw [he,mul_div_cancel_right]
  apply cancel
  apply Units.ext
  change incl R T (cut a (f.localValue i)) =
    incl R T (unit a b ^ d).val * incl R T (cut b (f.localValue j))
  rw [← map_mul,f.transition a b]

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
