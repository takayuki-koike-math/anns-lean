module

public import ANNS.ChapterIII.CuspDivisor

/-! # ANNS III.2.64. Coordinate axes as distinct prime divisors of the plane -/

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


abbrev axisFunction (i : Fin 2) : Sections plane.space ⊤ := Node.coord i

theorem axis_prime (i : Fin 2) : Prime ((Family.ofSection plane (axisFunction i)).germ origin) := by
  have hn : Node.parameter 0 i ≠ 0 := by
    intro e
    exact variable_ne_zero i ((Node.center_parameter i).symm.trans
      ((congrArg Node.center e).trans (map_zero _)))
  exact (Ideal.span_singleton_prime hn).mp (Node.prime i)

theorem axis_regular (i : Fin 2) : Regular plane (axisFunction i) := by
  let : PreconnectedSpace plane.space := inferInstanceAs (PreconnectedSpace (H 2))
  exact regular_of_prime Node.A.manifold (axis_prime i)

theorem axis_locus (i : Fin 2) : Node.axis i = zerosOf plane (axisFunction i) := by
  ext z
  rw [mem_zerosOf]
  have e : plane.value (U := ⊤) ⟨z,trivial⟩ (axisFunction i) = z i :=
    Atlas.value (Node.coord i) ⟨z,trivial⟩
  rw [e]
  rfl

def axisPrime (i : Fin 2) : PrimeSet plane := ⟨Node.axis i,
  zerosOf_prime Node.A.manifold (axis_regular i) (axis_irreducible i) (axis_locus i)⟩

theorem divisor_axis (i : Fin 2) : Principal.divisor Node.A.manifold
    (liftUnit (axis_regular i)) = single (axisPrime i) :=
  divisor_single Node.A.manifold (axis_regular i) (axisPrime i) (axis_locus i) (axis_prime i)

theorem distinct : axisPrime 0 ≠ axisPrime 1 := by
  intro h
  have hx : direction ∈ (axisPrime 0).val := rfl
  rw [h] at hx
  exact one_ne_zero (α := ℂ) hx

end PlaneCusp

end ANNS.ChapterIII.ComplexGeometry
