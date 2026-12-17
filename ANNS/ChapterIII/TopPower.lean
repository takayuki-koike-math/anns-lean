module

public import ANNS.ChapterIII.BigradedWords

/-! # ANNS III.1.25. Top power of a sum of commuting simple 2-forms -/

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

section
variable {R : Type*} [Semiring R]

theorem binomial_square_zero {x y : R} (hc : Commute x y) (hx : x * x = 0) (k : ℕ) :
    (x+y)^(k+1) = y^(k+1) + (k+1) • (x*y^k) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have hh : x * y^k * x = 0 := by
      rw [mul_assoc, ← (hc.pow_right k).eq, ← mul_assoc, hx, zero_mul]
    rw [pow_succ _ (k+1), ih, add_mul, mul_add, smul_mul_assoc, mul_add, hh,
      zero_add, mul_assoc x, ← pow_succ, ← (hc.pow_right (k+1)).eq,
      ← pow_succ, add_smul (k+1) 1, one_smul]
    ac_rfl

theorem power_simple_sum (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j))
    (hz : ∀ i, f i * f i = 0) :
    (∑ i, f i)^(n+1) = 0 ∧ (∑ i, f i)^n = n.factorial • (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := fun i : Fin n ↦ f i.succ
    have e := ih g (fun i j ↦ hc i.succ j.succ) (fun i ↦ hz i.succ)
    have h : Commute (f 0) (∑ i, g i) := Commute.sum_right _ _ _ (fun i _ ↦ hc _ _)
    rw [Fin.sum_univ_succ]
    constructor
    · rw [binomial_square_zero h (hz 0) (n+1), pow_succ _ (n+1), e.1]
      simp
    · rw [binomial_square_zero h (hz 0) n, e.1, zero_add, e.2, mul_smul_comm,
        smul_smul, ← Nat.factorial_succ,List.ofFn_succ,List.prod_cons]

end

theorem two_commutes (s : Side) (u v w : H n) :
    Commute (gen .hol u * gen .anti v) (gen s w) := by
  show _ * _ = _ * _
  rw [mul_assoc, eq_neg_of_add_eq_zero_left (gen_swap .anti s v w), mul_neg,
    ← mul_assoc, eq_neg_of_add_eq_zero_left (gen_swap .hol s u w), neg_mul, neg_neg, mul_assoc]

theorem simple_zero (a : ℂ) (u v : H n) :
    a • (gen .hol u * gen .anti v) * (a • (gen .hol u * gen .anti v)) = 0 := by
  have h : gen .hol u * gen .hol u = 0 := ι_sq_zero _
  rw [smul_mul_assoc,mul_smul_comm,← mul_assoc,
    (two_commutes .hol u v u).eq,← mul_assoc,h]
  simp

end ANNS.ChapterIII.Bidegree
