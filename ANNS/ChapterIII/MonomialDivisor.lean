module

public import ANNS.ChapterIII.AxisDivisor

/-! # ANNS III.2.64. Coordinate monomials and Laurent monomials on the plane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace PlaneCusp

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Coordinate VanishingOrder Atlas
open scoped ENat Weierstrass

open AnalyticGeometry AnalyticGeometry.Along AnalyticGeometry.Principal AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation


def monomial (a b : ℕ) := axisFunction 0 ^ a * axisFunction 1 ^ b

abbrev coordUnit (i : Fin 2) := liftUnit (axis_regular i)

theorem monomial_eq (a b : ℕ) :
    incl plane ⊤ (monomial a b) = (coordUnit 0 ^ a * coordUnit 1 ^ b).val := by
  rw [monomial,map_mul,map_pow,map_pow]
  rfl

theorem monomial_regular (a b : ℕ) : Regular plane (monomial a b) :=
  (unit_incl _).mp ((monomial_eq a b).symm ▸ (coordUnit 0 ^ a * coordUnit 1 ^ b).isUnit)

theorem divisor_monomial (a b : ℕ) :
    Principal.divisor Node.A.manifold (liftUnit (monomial_regular a b)) =
      a • single (axisPrime 0) + b • single (axisPrime 1) := by
  have e : liftUnit (monomial_regular a b) = coordUnit 0 ^ a * coordUnit 1 ^ b :=
    Units.ext (monomial_eq a b)
  rw [e,divisor_mul,divisor_pow,divisor_pow,coordUnit,coordUnit,divisor_axis,divisor_axis]

theorem example_2_64_monomial :
    Principal.divisor Node.A.manifold (liftUnit (monomial_regular 2 3)) =
      2 • single (axisPrime 0) + 3 • single (axisPrime 1) :=
  divisor_monomial 2 3

theorem divisor_laurent (a b : ℤ) :
    Principal.divisor Node.A.manifold (coordUnit 0 ^ a * coordUnit 1 ^ b) =
      a • single (axisPrime 0) + b • single (axisPrime 1) := by
  have e (i : Fin 2) (d : ℤ) : Principal.divisor Node.A.manifold (coordUnit i ^ d) =
      d • single (axisPrime i) := by
    rw [← divisor_axis]
    exact congrArg Multiplicative.toAdd (map_zpow (hom Node.A.manifold) (coordUnit i) d)
  rw [divisor_mul,e,e]

theorem laurent_pole (a b : ℤ) (k : ℕ) :
    Pole (Principal.divisor Node.A.manifold (coordUnit 0 ^ a * coordUnit 1 ^ b))
      (axisPrime 1) k ↔ 0 < k ∧ b = -(k : ℤ) := by
  rw [divisor_laurent,Pole]
  change (0 < k ∧ a • ((single (axisPrime 0)).val (axisPrime 1)) +
    b • ((single (axisPrime 1)).val (axisPrime 1)) = _) ↔ _
  simp [single_apply,Ne.symm distinct]

end PlaneCusp

end ANNS.ChapterIII.ComplexGeometry
