module

public import ANNS.ChapterIII.BladeLetters

/-! # ANNS III.2.105. Matching signs for a creation and an annihilation operator -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

theorem decompose (hi : i ∉ S) :
    ∃ z : ℂ,(z = 1 ∨ z = -1) ∧ blade (insert i S) = z • (covector i * blade S) := by
  obtain ⟨z,hz,he⟩ := missing hi
  exact ⟨z,hz,by rw [he,smul_smul]; rcases hz with rfl|rfl <;> simp⟩

theorem drop_absent (hi : i ∉ S) : insertAt i (blade S) = 0 := by
  induction S using Finset.induction_on with
  | empty => rw [blade_empty,insert_one]
  | @insert j S hj ih =>
    simp only [Finset.mem_insert,not_or] at hi
    obtain ⟨z,_,he⟩ := decompose hj
    rw [he,map_smul,insert_letter,ite_eq_right hi.1,ih hi.2,mul_zero,sub_zero,smul_zero]

theorem drop_prepend (hi : i ∉ S) :
    insertAt i (covector i * blade S) = blade S := by
  rw [insert_letter,ite_eq_left rfl,drop_absent hi,mul_zero,sub_zero]

theorem drop_present (hi : i ∈ S) :
    ∃ z : ℂ,(z = 1 ∨ z = -1) ∧ covector i * blade (S.erase i) = z • blade S ∧
      insertAt i (blade S) = z • blade (S.erase i) := by
  have hd := Finset.notMem_erase i S
  obtain ⟨z,hz,he⟩ := decompose hd
  rw [Finset.insert_erase hi] at he
  refine ⟨z,hz,?_,?_⟩
  · rw [he,smul_smul]
    rcases hz with rfl|rfl <;> simp
  · conv_lhs => rw [he,map_smul,drop_prepend hd]

theorem insertion_swap (i j : Fin (n+n)) (v : Alg n) :
    insertAt i (insertAt j v) = -insertAt j (insertAt i v) :=
  CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm ℂ (Letters n)))
    (LinearMap.proj i) (LinearMap.proj j) v

theorem insertion_twice (i : Fin (n+n)) (v : Alg n) :
    insertAt i (insertAt i v) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft (Q := (0 : QuadraticForm ℂ (Letters n)))
    (LinearMap.proj i) v

end ANNS.ChapterIII.Bidegree.FiberHodge
