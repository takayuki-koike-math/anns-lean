module

public import ANNS.ChapterIII.ComplexTangent
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # ANNS III.1.2, III.1.5, III.1.10. Constant exterior coordinates in the two frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent
open scoped TensorProduct

variable {n p q : ℕ}

/-- Letters in the order dz₁,…,dzₙ,dz̄₁,…,dz̄ₙ. -/
abbrev Letters (n : ℕ) := H (n+n)
abbrev Alg (n : ℕ) := ExteriorAlgebra ℂ (Letters n)

inductive Side | hol | anti

def letter (s : Side) : H n →ₗ[ℂ] Letters n where
  toFun v := match s with
    | .hol => Fin.append v 0
    | .anti => Fin.append 0 v
  map_add' u v := by
    funext i
    cases s <;> refine Fin.addCases (m := n) (n := n) ?_ ?_ i <;> intro j <;>
      simp only [Pi.add_apply,Fin.append_left,Fin.append_right,Pi.zero_apply,add_zero]
  map_smul' c v := by
    funext i
    cases s <;> refine Fin.addCases (m := n) (n := n) ?_ ?_ i <;> intro j <;>
      simp only [Pi.smul_apply,Fin.append_left,Fin.append_right,Pi.zero_apply,smul_zero,RingHom.id_apply]

def word (s : Side) (r : Fin p → H n) : Alg n :=
  ιMulti ℂ p (letter s ∘ r)

def gen (s : Side) (v : H n) : Alg n := ι ℂ (letter s v)

theorem gen_swap (s t : Side) (u v : H n) :
    gen s u * gen t v + gen t v * gen s u = 0 := ι_add_mul_swap _ _

theorem word_succ (s : Side) (v : H n) (r : Fin p → H n) :
    word s (Fin.cons v r) = gen s v * word s r := by
  unfold word
  rw [ιMulti_succ_apply]
  rfl

theorem word_append (s : Side) (r : Fin p → H n) (t : Fin q → H n) :
    word s (Fin.append r t) = word s r * word s t := by
  rw [word,word,word,ιMulti_mul_ιMulti]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

theorem word_zero (s : Side) (r : Fin 0 → H n) : word s r = 1 := by
  rw [word,ιMulti_zero_apply]

theorem word_comm (s t : Side) (r : Fin p → H n) (u : Fin q → H n) :
    word s r * word t u = ((-1:ℂ)^(q*p)) • (word t u * word s r) := by
  unfold word
  rw [ιMulti_mul_ιMulti_anticomm,Units.smul_def]
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,← Int.cast_smul_eq_zsmul ℂ,
    Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem gen_word_comm (s t : Side) (v : H n) (u : Fin q → H n) :
    gen s v * word t u = ((-1:ℂ)^q) • (word t u * gen s v) := by
  unfold word gen
  rw [ι_mul_ιMulti_anticomm,Units.smul_def]
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,← Int.cast_smul_eq_zsmul ℂ,
    Int.cast_pow,Int.cast_neg,Int.cast_one]

end ANNS.ChapterIII.Bidegree
