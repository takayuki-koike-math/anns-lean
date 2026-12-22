module

public import ANNS.ChapterIII.BladeContraction
public import ANNS.ChapterIII.GramMatrixElements

/-! # ANNS III.2.105. Pointwise adjoint of multiplication by a coframe letter -/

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

def create (i : Fin (n+n)) : Module.End ℂ (Alg n) := LinearMap.mulLeft ℂ (covector i)

theorem create_apply (i : Fin (n+n)) (v : Alg n) : create i v = covector i * v := rfl

theorem gram_inserted (hi : i ∉ T) (v : Alg n) :
    gram (covector i * v) (blade T) = 0 := by
  refine blades (fun w ↦ gram (covector i * w) (blade T) = 0) ?_
    (by simp) ?_ ?_ v
  · intro S
    by_cases hs : i ∈ S
    · rw [repeated hs,gram_zero]
    obtain ⟨z,_,he⟩ := missing hs
    have hn : insert i S ≠ T := by rintro rfl; simp at hi
    rw [he,gram_smul,gram_basis,ite_eq_right hn,mul_zero]
  · intro a b ha hb
    rw [mul_add,gram_add,ha,hb,add_zero]
  · intro z a ha
    rw [mul_smul_comm,gram_smul,ha,mul_zero]

theorem adjoint_create (i : Fin (n+n)) : Adjoint (create i) (insertAt i) := by
  apply adjoint_of_basis
  intro S T
  rw [create_apply]
  by_cases ht : i ∈ T
  · obtain ⟨z,hz,hc,he⟩ := drop_present ht
    rw [he,gram_smul',gram_basis]
    by_cases hs : S = T.erase i
    · subst S
      rw [hc,gram_smul,gram_basis,ite_eq_left rfl,ite_eq_left rfl]
      rcases hz with rfl|rfl <;> simp
    rw [ite_eq_right hs,mul_zero]
    by_cases hm : i ∈ S
    · rw [repeated hm,gram_zero]
    obtain ⟨c,_,hc⟩ := missing hm
    have hn : insert i S ≠ T :=
      fun h ↦ hs (by rw [← h,Finset.erase_insert hm])
    rw [hc,gram_smul,gram_basis,ite_eq_right hn,mul_zero]
  rw [drop_absent ht,gram_zero',gram_inserted ht]

end ANNS.ChapterIII.Bidegree.FiberHodge
