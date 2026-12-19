module

public import ANNS.ChapterIII.CoframeGram

/-! # ANNS III.2.105. Complex conjugation of the coframe product -/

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

theorem flip_code {p' q' : ℕ} (J : Positivity.Index p n) (K : Positivity.Index q n)
    (R : Positivity.Index p' n) (S : Positivity.Index q' n)
    (h : code K J = code S R) : code J K = code R S := by
  obtain ⟨rfl,rfl⟩ := degree_unique h
  obtain ⟨rfl,rfl⟩ := code_eq.mp h
  rfl

theorem gram_blade_bar (S T : Idx n) :
    gram (barAlg n (blade S)) (barAlg n (blade T)) = conj (gram (blade S) (blade T)) := by
  obtain ⟨p,q,J,K,rfl⟩ := exterior_decode S
  obtain ⟨p',q',R,D,rfl⟩ := exterior_decode T
  rw [gram_basis,blade,blade,← monomial_basis,← monomial_basis,bar_monomial,bar_monomial,
    gram_smul,gram_smul',monomial_basis,monomial_basis,gram_basis]
  by_cases e : code J K = code R D
  · obtain ⟨rfl,rfl⟩ := degree_unique e
    obtain ⟨rfl,rfl⟩ := code_eq.mp e
    rw [ite_eq_left rfl,ite_eq_left rfl,map_pow,map_neg,map_one,mul_one]
    rw [← sq,← pow_mul,Nat.mul_comm _ 2,pow_mul,neg_one_sq,one_pow]
  rw [ite_eq_right e,ite_eq_right (mt (flip_code J K R D) e),mul_zero,mul_zero,map_zero]

theorem gram_bar (v w : Alg n) :
    gram (barAlg n v) (barAlg n w) = conj (gram v w) := by
  refine blades (fun t ↦ gram (barAlg n t) (barAlg n w) = conj (gram t w))
    ?_ (by simp) ?_ ?_ v
  · intro S
    refine blades (fun t ↦ gram (barAlg n (blade S)) (barAlg n t) =
        conj (gram (blade S) t)) (gram_blade_bar S) (by simp) ?_ ?_ w
    · intro a b ha hb
      rw [map_add,gram_add',ha,hb,gram_add',map_add]
    · intro z a ha
      rw [barAlg_smul,gram_smul',ha,gram_smul',map_mul]
  · intro a b ha hb
    rw [map_add,gram_add,ha,hb,gram_add,map_add]
  · intro z a ha
    rw [barAlg_smul,gram_smul,ha,gram_smul,map_mul]

end ANNS.ChapterIII.Bidegree.FiberHodge
