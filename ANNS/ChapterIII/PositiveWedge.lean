module

public import ANNS.ChapterIII.TopWord

/-! # ANNS III.1.5–7. The phase of (94) and the positive volume form in the exterior algebra -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

variable {n p q : ℕ}

theorem conj_append (r : Fin p → H n) (u : Fin q → H n) :
    (fun j ↦ conj (Fin.append r u j)) =
      Fin.append (fun j ↦ conj (r j)) (fun j ↦ conj (u j)) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

theorem phase (p q : ℕ) :
    I ^ (p*p) * I ^ (q*q) * (-1:ℂ)^(q*p) = I^((p+q)*(p+q)) := by
  rw [show (p+q)*(p+q) = p*p + q*q + 2*(q*p) by ring,pow_add,pow_add,
    pow_mul I 2,I_sq]

theorem pair_append (r s : Fin p → H n) (u v : Fin q → H n) :
    pair r s * pair u v = pair (Fin.append r u) (Fin.append s v) := by
  simp only [pair,conj_append,word_append]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,
    ← mul_assoc (word .anti _) (word .hol _),word_comm .anti .hol,
    smul_mul_assoc,mul_smul_comm,smul_smul,phase]
  simp only [mul_assoc]

theorem pair_single (r s : H n) :
    pair ![r] ![s] = I • (gen .hol r * gen .anti (conj s)) := by
  simp [pair,word,gen,ιMulti_succ_apply]

theorem append_one (A : Fin (1+p) → H n) :
    Fin.append ![A 0] (fun j : Fin p ↦ A (Fin.natAdd 1 j)) = A := by
  funext i
  refine Fin.addCases (m := 1) (n := p) ?_ ?_ i
  · intro j; fin_cases j; rfl
  · intro j; rw [Fin.append_right]

theorem pair_rows_two (A B : Fin p → H n) :
    pair A B = (List.ofFn (fun j ↦ I • (gen .hol (A j) * gen .anti (conj (B j))))).prod := by
  induction p with
  | zero => simp [pair,word_zero]
  | succ p ih =>
    revert A B
    rw [Nat.add_comm p 1]
    intro A B
    let D := fun j : Fin p ↦ A (Fin.natAdd 1 j)
    let E := fun j : Fin p ↦ B (Fin.natAdd 1 j)
    let test (r s : H n) := I • (gen .hol r * gen .anti (conj s))
    have hs : (fun j ↦ test (A j) (B j)) =
        Fin.append ![test (A 0) (B 0)] (fun j ↦ test (D j) (E j)) := by
      funext i
      refine Fin.addCases (m := 1) (n := p) ?_ ?_ i
      · intro j; fin_cases j; rfl
      · intro j; rw [Fin.append_right]
    change _ = (List.ofFn (fun j ↦ test (A j) (B j))).prod
    rw [hs,List.ofFn_fin_append,List.prod_append,List.ofFn_succ,List.ofFn_zero]
    change _ = (test (A 0) (B 0) * 1) *
      (List.ofFn (fun j ↦ I • (gen .hol (D j) * gen .anti (conj (E j))))).prod
    rw [mul_one,← ih]
    unfold test
    rw [← pair_single,pair_append,append_one,append_one]

theorem pair_rows (A : Fin p → H n) :
    pair A A = (List.ofFn (fun j ↦ I • (gen .hol (A j) * gen .anti (conj (A j))))).prod :=
  pair_rows_two A A

end ANNS.ChapterIII.Bidegree
