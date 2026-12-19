module

public import ANNS.ChapterIII.LeftStar
public import ANNS.ChapterIII.GramConjugation

/-! # ANNS III.2.105. Conjugation, the sign of the square and the inverse -/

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

theorem hodge_bar (v : Alg n) : hodge n (barAlg n v) = barAlg n (hodge n v) := by
  symm
  apply hodge_unique
  intro t
  rw [← map_mul,density_bar]
  have he := hodge_pair v (barAlg n t)
  rw [barAlg_twice] at he
  rw [he,← gram_bar,barAlg_twice]

theorem hodge_twice_basis (S : Idx n) :
    hodge n (hodge n (blade S)) = (-1:ℂ)^S.card • blade S := by
  rw [hodge_blade,map_smul,hodge_bar,hodge_blade,barAlg_smul,barAlg_twice,compl_compl,
    complement_sign,map_mul,map_pow,map_neg,map_one,smul_smul,mul_left_comm,
    phase_unit,mul_one]

theorem hodge_four (v : Alg n) : hodge n (hodge n (hodge n (hodge n v))) = v := by
  refine blades (fun w ↦ hodge n (hodge n (hodge n (hodge n w))) = w)
    ?_ (by simp) (fun x y hx hy ↦ by simp only [map_add,hx,hy])
      (fun z x hx ↦ by simp only [map_smul,hx]) v
  intro S
  rw [hodge_twice_basis,map_smul,map_smul,hodge_twice_basis,smul_smul,← sq,← pow_mul,
    Nat.mul_comm _ 2,pow_mul,neg_one_sq,one_pow,one_smul]

def starOp (n : ℕ) : Alg n ≃ₗ[ℂ] Alg n where
  toLinearMap := hodge n
  invFun v := hodge n (hodge n (hodge n v))
  left_inv := hodge_four
  right_inv := hodge_four

theorem starOp_apply (v : Alg n) : starOp n v = hodge n v := rfl

theorem isometry_blades (S T : Idx n) :
    gram (hodge n (blade S)) (hodge n (blade T)) = gram (blade S) (blade T) := by
  rw [hodge_blade,hodge_blade,gram_smul,gram_smul',gram_bar,gram_basis,gram_basis]
  by_cases h : S = T
  · subst T
    rw [ite_eq_left rfl,ite_eq_left rfl,map_one,mul_one,phase_unit]
  · simp [h]

end ANNS.ChapterIII.Bidegree.FiberHodge
