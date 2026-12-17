module

public import ANNS.ChapterIII.CurrentPull

/-! # ANNS III.1, p.373. Conjugating test forms and currents -/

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

def testBar (U : Opens (H n)) : Test U →ₗ⋆[ℂ] Test U where
  toFun := barTest
  map_add' φ ψ := TestFunction.ext fun y ↦ map_add (starRingEnd ℂ) (φ y) (ψ y)
  map_smul' c φ := TestFunction.ext fun y ↦ map_mul (starRingEnd ℂ) c (φ y)

theorem includeForm_bar (η : Field (Test U) n) :
    includeForm U (barField (testBar U) η) = barField (barScalar U) (includeForm U η) := by
  induction η using TensorProduct.inductionOn with
  | tmul φ v =>
    rw [barField_basic,includeForm_pure,includeForm_pure,barField_basic]
    rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem pullTest_bar (h : Biholomorphic F G U V) (η : Field (Test V) n) :
    pullTest h (barField (testBar V) η) = barField (testBar U) (pullTest h η) := by
  apply includeForm_injective
  rw [include_pullTest,includeForm_bar,includeForm_bar,include_pullTest,Substitution.pullForm_bar]

theorem action_bar (S : Field (Current U) n) (η : Field (Test U) n) :
    action U (barField (barCurrent U) S) η = conj (action U S (barField (testBar U) η)) := by
  induction S using TensorProduct.inductionOn with
  | tmul T v =>
    induction η using TensorProduct.inductionOn with
    | tmul φ a =>
      rw [barField_basic,barField_basic,action_basic,action_basic,map_mul (starRingEnd ℂ)]
      change density n (barAlg n v * a) * conj (T (barTest φ)) =
        conj (density n (v * barAlg n a)) * conj (T (barTest φ))
      rw [← density_bar,map_mul (barAlg n),barAlg_twice]
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | add x y hx hy =>
    rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hx,hy,map_add]

theorem pullCurrent_bar (h : Biholomorphic F G U V) (T : Field (Current V) n) :
    pullCurrent h (barField (barCurrent V) T) = barField (barCurrent U) (pullCurrent h T) := by
  apply action_ext
  intro φ a
  rw [pullCurrent_action,action_bar,action_bar,pullCurrent_action,pullTest_bar]

theorem pullCurrent_real (h : Biholomorphic F G U V) (T : Field (Current V) n) :
    barField (barCurrent U) (pullCurrent h T) = pullCurrent h T ↔ barField (barCurrent V) T = T := by
  rw [← pullCurrent_bar]
  exact (currentEquiv h).injective.eq_iff

end ANNS.ChapterIII.Bidegree
