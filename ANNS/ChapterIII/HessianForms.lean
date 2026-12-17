module

public import ANNS.ChapterIII.Dolbeault
public import ANNS.ChapterIII.Hessian
public import ANNS.ChapterIII.OmegaPower
public import ANNS.ChapterIII.Realize11

/-! # ANNS III.1.11. Evaluating i ∂∂̄ of a smooth scalar as a (1,1)-form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open OneOne Levi TensorProduct
variable {Ω : Opens (H n)} {x : H n}

def evaluate (Ω : Opens (H n)) (x : H n) : Field (Scalar Ω) n →ₗ[ℂ] Alg n :=
  (TensorProduct.lid ℂ (Alg n)).toLinearMap.comp
    (TensorProduct.map ((LinearMap.proj x).comp (smoothScalars Ω).subtype) LinearMap.id)

@[simp] theorem evaluate_basic (f : Scalar Ω) (a : Alg n) :
    evaluate Ω x (f ⊗ₜ[ℂ] a) = f.val x • a := by
  rw [evaluate,LinearMap.comp_apply,map_tmul]
  exact TensorProduct.lid_tmul _ _

theorem hessian_entry (f : Scalar Ω) (hx : x ∈ Ω) (i j : Fin n) :
    (partialOp (direction Ω) .hol i (partialOp (direction Ω) .anti j f)).val x =
      hessian f.val x i j := by
  rw [partial_hol _ _ hx,hessian_apply]
  apply Wirtinger.D_congr
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using partial_anti j f hy

theorem iddbar_form (f : Scalar Ω) (hx : x ∈ Ω) :
    evaluate Ω x (I • onForms Ω .hol (onForms Ω .anti (f ⊗ₜ[ℂ] 1))) =
      ppForm singleRow (hessian f.val x) := by
  simp only [onForms,derivative,derive_simple,map_sum,map_smul,evaluate_basic,hessian_entry f hx,
    mul_one,ppForm,singleRow_words,pair_single,e_conj,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

theorem iddbar_real (f : Scalar Ω) (hr : ∀ y ∈ Ω, conj (f.val y) = f.val y) (hx : x ∈ Ω) :
    let w := evaluate Ω x (I • onForms Ω .hol (onForms Ω .anti (f ⊗ₜ[ℂ] 1)))
    barAlg n w = w := by
  dsimp only
  rw [iddbar_form f hx,formula_95_real]
  exact hessian_real ((scalar_smooth f hx).of_le (by simp))
    (by filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using hr y hy)

end ANNS.ChapterIII.Bidegree
