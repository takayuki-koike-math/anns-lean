module

public import ANNS.ChapterIII.TransposeDolbeault
public import ANNS.ChapterIII.CurrentReality

/-! # ANNS III.1, p.373. Formula (125) for all currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open MeasureTheory Positivity

open Transport

theorem formula_125_currents (h : Biholomorphic F G U V) (t : Side) (S : Field (Current V) n) :
    pullCurrent h (onCurrents V t S) = onCurrents U t (pullCurrent h S) := by
  rw [← component_expansion S]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨p,q,J,K,rfl⟩ := exterior_decode j
  rw [← monomial_basis]
  exact formula_125_homogeneous h t (pure_mem _ _ _)

theorem pullCurrent_d (h : Biholomorphic F G U V) (S : Field (Current V) n) :
    pullCurrent h (d (currentDirection V) S) = d (currentDirection U) (pullCurrent h S) :=
  intertwine_d (pullCurrent h) (R := currentDirection V) (S := currentDirection U)
    (formula_125_currents h) S

theorem pullCurrent_dc (h : Biholomorphic F G U V) (S : Field (Current V) n) :
    pullCurrent h (dc (currentDirection V) S) = dc (currentDirection U) (pullCurrent h S) :=
  intertwine_dc (pullCurrent h) (R := currentDirection V) (S := currentDirection U)
    (formula_125_currents h) S

theorem pullCurrent_ddc (h : Biholomorphic F G U V) (S : Field (Current V) n) :
    pullCurrent h (d (currentDirection V) (dc (currentDirection V) S)) =
      d (currentDirection U) (dc (currentDirection U) (pullCurrent h S)) := by
  rw [pullCurrent_d,pullCurrent_dc]

theorem pullTest_dc (h : Biholomorphic F G U V) (η : Field (Test V) n) :
    pullTest h (dc (TestOp V) η) = dc (TestOp U) (pullTest h η) :=
  intertwine_dc (pullTest h) (R := TestOp V) (S := TestOp U) (formula_125_tests h) η

theorem pullTest_ddc (h : Biholomorphic F G U V) (η : Field (Test V) n) :
    pullTest h (d (TestOp V) (dc (TestOp V) η)) =
      d (TestOp U) (dc (TestOp U) (pullTest h η)) := by
  rw [intertwine_d (pullTest h) (R := TestOp V) (S := TestOp U) (formula_125_tests h),
    pullTest_dc]

end ANNS.ChapterIII.Bidegree
