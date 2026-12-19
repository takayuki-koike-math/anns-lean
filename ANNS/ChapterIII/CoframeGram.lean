module

public import ANNS.ChapterIII.MonomialProducts

/-! # ANNS III.2.105. Hermitian products in a unitary coframe, linear in the first entry -/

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

def gram (v w : Alg n) : ℂ :=
  ∑ S : Idx n,(exteriorBasis n).repr v S * conj ((exteriorBasis n).repr w S)

theorem gram_basis (S T : Idx n) : gram (blade S) (blade T) = if S = T then 1 else 0 := by
  simp [gram,blade,Finsupp.single_apply]

theorem gram_coeff (S : Idx n) (v : Alg n) : gram v (blade S) = (exteriorBasis n).repr v S := by
  simp [gram,blade,Finsupp.single_apply]

theorem gram_symm (v w : Alg n) : gram v w = conj (gram w v) := by
  simp [gram,mul_comm]

@[simp] theorem gram_zero (v : Alg n) : gram 0 v = 0 := by simp [gram]
@[simp] theorem gram_zero' (v : Alg n) : gram v 0 = 0 := by simp [gram]
theorem gram_add (v u w : Alg n) : gram (v+u) w = gram v w + gram u w := by
  simp [gram,add_mul,Finset.sum_add_distrib]
theorem gram_add' (v u w : Alg n) : gram v (u+w) = gram v u + gram v w := by
  simp [gram,mul_add,Finset.sum_add_distrib]
theorem gram_smul (z : ℂ) (v w : Alg n) : gram (z • v) w = z * gram v w := by
  simp [gram,Finset.mul_sum,mul_assoc]
theorem gram_smul' (z : ℂ) (v w : Alg n) : gram v (z • w) = conj z * gram v w := by
  simp [gram,Finset.mul_sum,mul_left_comm]

theorem gram_ext (h : ∀ a,gram v a = gram w a) : v = w := by
  apply (exteriorBasis n).repr.injective
  ext S : 1
  simpa only [gram_coeff] using h (blade S)

theorem gram_diag (v : Alg n) :
    gram v v = ↑(∑ S : Idx n,‖(exteriorBasis n).repr v S‖ ^ 2) := by
  simp [gram,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem gram_nonneg (v : Alg n) : 0 ≤ gram v v := by
  rw [gram_diag,Complex.nonneg_iff]
  refine ⟨?_,rfl⟩
  rw [Complex.ofReal_re]
  exact Finset.sum_nonneg fun S _ ↦ sq_nonneg ‖(exteriorBasis n).repr v S‖

theorem gram_pos (h : v ≠ 0) : 0 < gram v v := by
  rw [gram_diag,Complex.pos_iff]
  refine ⟨?_,rfl⟩
  rw [Complex.ofReal_re]
  have he : ∃ S : Idx n,(exteriorBasis n).repr v S ≠ 0 := by
    by_contra! e
    exact h ((exteriorBasis n).repr.injective (by ext i : 1; simp [e]))
  obtain ⟨S,hS⟩ := he
  exact Finset.sum_pos' (fun T _ ↦ sq_nonneg ‖(exteriorBasis n).repr v T‖) ⟨S,Finset.mem_univ _,sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr hS)⟩

end ANNS.ChapterIII.Bidegree.FiberHodge
