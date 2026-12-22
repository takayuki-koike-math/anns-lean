module

public import ANNS.ChapterIII.CoframeBrackets
public import ANNS.ChapterIII.LefschetzStar

/-! # ANNS III.2.106. Parity when a basic covector is moved past the Hodge star -/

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

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


theorem grade_letter (i : Fin (n+n)) (v : Alg n) :
    hodge n (hodge n (covector i * v)) = -(covector i * hodge n (hodge n v)) := by
  induction v using blades with
  | hb S =>
    by_cases hi : i ∈ S
    · rw [hodge_twice_basis,mul_smul_comm,repeated hi,map_zero,map_zero,smul_zero,neg_zero]
    obtain ⟨z,_,he⟩ := missing hi
    rw [hodge_twice_basis,mul_smul_comm,he,map_smul,map_smul,hodge_twice_basis,
      Finset.card_insert_of_notMem hi,pow_succ,mul_neg_one,neg_smul,smul_neg,smul_comm]
  | hz => simp
  | ha u v hu hv =>
    rw [mul_add,map_add,map_add,hu,hv,map_add,map_add,mul_add,neg_add]
  | hs z u h =>
    rw [mul_smul_comm,map_smul,map_smul,h,map_smul,map_smul,mul_smul_comm,smul_neg]

theorem move_grade (s : Side) (i : Fin n) (v : Alg n) :
    basisGen s i * hodge n (hodge n v) = v * basisGen s i := by
  induction v using blades with
  | hb S =>
    obtain ⟨p,q,J,K,rfl⟩ := exterior_decode S
    rw [hodge_twice_basis,cardinal,blade,← monomial_basis,monomial,mul_smul_comm,
      gen_sign,smul_smul,← mul_pow]
    simp
  | hz => simp
  | ha u v hu hv =>
    rw [map_add,map_add,mul_add,hu,hv,add_mul]
  | hs z u h =>
    rw [map_smul,map_smul,mul_smul_comm,h,smul_mul_assoc]

theorem hodge_eh (i : Fin n) (v : Alg n) : hodge n (eh i (hodge n v)) = -ca i v := by
  apply gram_ext
  intro w
  rw [← hodge_pair,eh,create_apply,grade_letter,covector_hol,move_grade,neg_mul,
    map_neg,mul_assoc]
  have he : barAlg n (ea i w) = basisGen .hol i * barAlg n w := by
    rw [ea,create_apply,covector_anti,map_mul,bar_basis]; rfl
  rw [← he,hodge_pair,← neg_one_smul ℂ (ca i v),gram_smul,neg_one_mul]
  exact congrArg Neg.neg ((adjoint_create (anti i)).symm v w).symm

theorem hodge_ea (i : Fin n) (v : Alg n) : hodge n (ea i (hodge n v)) = -ch i v := by
  apply gram_ext
  intro w
  rw [← hodge_pair,ea,create_apply,grade_letter,covector_anti,move_grade,neg_mul,
    map_neg,mul_assoc]
  have he : barAlg n (eh i w) = basisGen .anti i * barAlg n w := by
    rw [eh,create_apply,covector_hol,map_mul,bar_basis]; rfl
  rw [← he,hodge_pair,← neg_one_smul ℂ (ch i v),gram_smul,neg_one_mul]
  exact congrArg Neg.neg ((adjoint_create (hol i)).symm v w).symm

end ANNS.ChapterIII.Bidegree.FiberHodge
