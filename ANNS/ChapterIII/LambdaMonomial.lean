module

public import ANNS.ChapterIII.InsertionSigns
public import ANNS.ChapterIII.LefschetzCount

/-! # ANNS III.2.105. The signed double deletion formula of the solution on p.903 -/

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

theorem lambda_cons (i : Fin n) (a : Fin p → Fin n) (b : Fin q → Fin n) :
    Λ n (letters .hol (Fin.cons i a) * letters .anti b) =
      eh i (Λ n (letters .hol a * letters .anti b)) +
      ∑ s,if i = b s then (I * (-1:ℂ)^(p+1+s.val)) •
        (letters .hol a * deleted .anti b s) else 0 := by
  rw [letters_cons,mul_assoc,← eh_mul,Λ_eh,ca_through,ca_letters,Finset.mul_sum,
    Finset.smul_sum,Finset.smul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split
  · rw [mul_smul_comm,smul_smul,smul_smul,← neg_smul,pow_add,pow_succ]
    congr 1
    ring
  · simp

theorem lambda_indices (a : Fin p → Fin n) (b : Fin q → Fin n) :
    Λ n (letters .hol a * letters .anti b) =
      ∑ r,∑ s,if a r = b s then
        (I * (-1:ℂ)^(p+r.val+s.val)) •
          (deleted .hol a r * deleted .anti b s) else 0 := by
  induction p with
  | zero => simp [letters_nil,Λ_letters]
  | succ p ih =>
    rw [← Fin.cons_self_tail a,lambda_cons,ih,Fin.sum_univ_succ,add_comm]
    simp only [Fin.cons_zero,deleted_zero,Fin.val_zero,Nat.add_zero,map_sum,
      Fin.cons_succ,Fin.val_succ,deleted_succ]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split
    · rw [map_smul,eh_mul,mul_assoc,show p + 1 + (r.val + 1) = p + r.val + 2 by omega,
        show p + r.val + 2 + s.val = (p + r.val + s.val) + 2 by omega,
        pow_add _ _ 2,neg_one_sq,mul_one]
    · exact map_zero _

theorem lambda_monomial (J : Positivity.Index p n) (K : Positivity.Index q n) :
    (starOp n).symm (L n (starOp n (monomial J K))) =
      ∑ r,∑ s,if J r = K s then
        (I * (-1:ℂ)^(p+r.val+s.val)) •
          (deleted .hol J r * deleted .anti K s) else 0 := by
  rw [← lambda_star,indexed,lambda_indices]

end ANNS.ChapterIII.Bidegree.FiberHodge
