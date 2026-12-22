module

public import ANNS.ChapterIII.DeleteFactor
public import ANNS.ChapterIII.CoframeBrackets

/-! # ANNS III.2.105. Moving a contraction through the holomorphic block and deleting an antiholomorphic factor -/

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

theorem ca_through (i : Fin n) (a : Fin p → Fin n) (w : Alg n) :
    ca i (letters .hol a * w) =
      (-1:ℂ)^p • (letters .hol a * ca i w) := by
  induction p with
  | zero => simp [letters_nil]
  | succ p ih =>
    rw [← Fin.cons_self_tail a,letters_cons,mul_assoc,← eh_mul,ca_eh,ih,map_smul,
      eh_mul,← mul_assoc,pow_succ,mul_smul,neg_smul,one_smul,smul_neg]

theorem ca_letters (i : Fin n) (a : Fin q → Fin n) :
    ca i (letters .anti a) =
      ∑ s,if i = a s then (-1:ℂ)^s.val • deleted .anti a s else 0 := by
  induction q with
  | zero => simp [letters_nil,ca,insert_one]
  | succ q ih =>
    rw [← Fin.cons_self_tail a,letters_cons,← ea_mul,ca_ea,ih,Fin.sum_univ_succ,
      Fin.cons_zero,deleted_zero,Fin.val_zero,pow_zero,one_smul,map_sum,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.cons_succ,deleted_succ,Fin.val_succ,pow_succ,mul_smul,neg_smul,one_smul,
      smul_neg]
    split
    · rw [map_smul,ea_mul]
    · simp

theorem ch_letters (i : Fin n) (a : Fin q → Fin n) :
    ch i (letters .anti a) = 0 := by
  induction q with
  | zero => simp [letters_nil,ch,insert_one]
  | succ q ih =>
    rw [← Fin.cons_self_tail a,letters_cons,← ea_mul,ch_ea,ih,map_zero,neg_zero]

theorem Λ_letters (a : Fin q → Fin n) : Λ n (letters .anti a) = 0 := by
  simp [Λ_apply,ch_letters]

end ANNS.ChapterIII.Bidegree.FiberHodge
