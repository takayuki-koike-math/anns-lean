module

public import ANNS.ChapterIII.PullLetter

/-! # ANNS III.2.105. Adjoint and contraction for exterior pullbacks in all degrees -/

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

theorem insertion_back_letter (M : Mat n) (i j : Fin (n+n)) (v : Alg n) :
    insertAt i (back M (covector j * v)) =
      block M j i • back M v - back M (covector j) * insertAt i (back M v) := by
  rw [map_mul,covector,back,ExteriorAlgebra.map_apply_ι,insert_mul]
  rfl

theorem insertion_back (M : Mat n) (i : Fin (n+n)) (v : Alg n) :
    insertAt i (back M v) = ∑ j,block M j i • back M (insertAt j v) := by
  refine letter_induction (fun t ↦ insertAt i (back M t) =
    ∑ j,block M j i • back M (insertAt j t)) (by simp [insert_one]) ?_ ?_ ?_ v
  · intro a b ha hb
    simp only [map_add,ha,hb,smul_add,Finset.sum_add_distrib]
  · intro z a ha
    simp only [map_smul,ha,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  intro j t ht
  rw [insertion_back_letter,ht,Finset.mul_sum]
  simp only [insert_letter,map_sub,apply_ite (back M),map_zero,map_mul,smul_sub,
    Finset.sum_sub_distrib,← mul_smul_comm,smul_ite,smul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem gram_letter (i : Fin (n+n)) (v w : Alg n) :
    gram (covector i * v) w = gram v (insertAt i w) :=
  adjoint_create i v w

theorem back_unit (M : Mat n) (v : Alg n) : gram (back M v) 1 = gram v 1 := by
  refine letter_induction (fun t ↦ gram (back M t) 1 = gram t 1)
    (by rw [map_one]) ?_ ?_ ?_ v
  · intro a b ha hb
    rw [map_add,gram_add,ha,hb,gram_add]
  · intro z a ha
    rw [map_smul,gram_smul,ha,gram_smul]
  · intro i a _
    simp only [map_mul,back_letter,Finset.sum_mul,gram_sum,smul_mul_assoc,gram_smul,
      gram_letter,insert_one,gram_zero',mul_zero,Finset.sum_const_zero]

theorem adjoint_back (M : Mat n) : Adjoint (back M).toLinearMap (back Mᴴ).toLinearMap := by
  intro v w
  change gram (back M v) w = gram v (back Mᴴ w)
  revert w
  refine letter_induction (fun t ↦ ∀ a,gram (back M t) a = gram t (back Mᴴ a))
    ?_ ?_ ?_ ?_ v
  · intro w
    rw [map_one,gram_symm,gram_symm (1:Alg n) (back Mᴴ w),back_unit]
  · intro a b ha hb w
    rw [map_add,gram_add,ha,hb,gram_add]
  · intro z a ha w
    rw [map_smul,gram_smul,ha,gram_smul]
  · intro i a ha w
    rw [map_mul,gram_letter,insertion_back,back_letter,Finset.sum_mul,gram_sum,gram_sum']
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_mul_assoc,gram_smul,gram_letter,ha,gram_smul',block_adjoint]

end ANNS.ChapterIII.Bidegree.FiberHodge
