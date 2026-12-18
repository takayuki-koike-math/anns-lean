module

public import Oka.CurveClosedFibre
public import Oka.CurveJumpLocus
public import Oka.CurveEuler

/-! Upper semicontinuity, analytic jump loci, base change and the index on closed fibres. -/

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


def fibreEuler (p : Y) := alternating (fun i => actual c u M i p)

include a h hf hM

theorem actual_upper : UpperSemicontinuous (actual c u M q) := by
  rw [actual_eq c u M q a]
  exact semicontinuity c u M q a h hf hM

theorem actual_jump (n : ℕ) : AnalyticSubset B {p | n ≤ actual c u M q p} := by
  rw [actual_eq c u M q a]
  exact jump_analytic c u M q a h hf hM n

theorem actual_comparison (p : Y) :
    FibreComparison c u M q a p ↔ ∃ t : ℕ, FreeNear (Parameter.image u M (q+1)) p t :=
  (comparison_equiv c u M q a h p).trans (comparison_iff_free c u M q a h hf hM p)

theorem actual_constant (p : Y) (r : ℕ) :
    (∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, actual c u M q y = r) ↔
      FreeNear (Parameter.image u M q) p r ∧
      ∃ t : ℕ, FreeNear (Parameter.image u M (q+1)) p t := by
  rw [actual_eq c u M q a]
  exact constant_iff_free c u M q a h hf hM p r

theorem actual_thick_formula (p : Y) (n : ℕ) :
    actualThick c u M q p n = n * genericNumber c u M q p +
      correction c u M q p n + correction c u M (q+1) p n := by
  rw [actualThick_eq c u M q a]
  exact thick_formula c u M q a h hf hM p n

theorem fibre_euler : IsLocallyConstant (fibreEuler c u M) := by
  have he : fibreEuler c u M = euler c u M := by
    funext p
    unfold fibreEuler euler
    exact congrArg alternating (funext fun i => congrFun (actual_eq c u M i a) p)
  rw [he]
  exact euler_locally_constant c u M a h hf hM

end Oka.Grauert.Curve
