module

public import ANNS.ChapterIII.LocalFunctionsRing

/-! # ANNS III.2.19. The wedge product, scalar embedding and pullback as algebra maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

def scalar (U : Opens (H n)) : Scalar U →ₐ[ℂ] Local U :=
  Algebra.TensorProduct.includeLeft

theorem scalar_eq (a : Scalar U) : scalar U a = a ⊗ₜ[ℂ] (1 : Alg n) := rfl

theorem wedge_simple (a b : Scalar U) (u v : Alg n) :
    (a ⊗ₜ[ℂ] u) * (b ⊗ₜ[ℂ] v) = (a*b) ⊗ₜ[ℂ] (u*v) :=
  Algebra.TensorProduct.tmul_mul_tmul a b u v

theorem wedge_scalar (a : Scalar U) (v : Local U) : scalar U a * v = times a v := by
  induction v using TensorProduct.inductionOn with
  | add _ _ hu hv => rw [mul_add,map_add,hu,hv]
  | tmul b w => rw [scalar_eq,wedge_simple,one_mul]; rfl

theorem scalar_comm (a : Scalar U) (v : Local U) : scalar U a * v = v * scalar U a := by
  induction v using TensorProduct.inductionOn with
  | add _ _ hu hv => rw [mul_add,add_mul,hu,hv]
  | tmul b w => rw [scalar_eq,wedge_simple,wedge_simple,mul_one,one_mul,mul_comm a]

theorem scalar_eval (a : Scalar U) (x : H n) :
    evaluate U x (scalar U a) = a.val x • 1 := evaluate_basic (x := x) a _

theorem wedge_eval (u v : Local U) (x : H n) :
    evaluate U x (u*v) = evaluate U x u * evaluate U x v := by
  induction u using TensorProduct.inductionOn with
  | add _ _ hu hv => rw [add_mul,map_add,map_add,add_mul,hu,hv]
  | tmul a u =>
    induction v using TensorProduct.inductionOn with
    | add _ _ hu hv => rw [mul_add,map_add,map_add,mul_add,hu,hv]
    | tmul b v =>
      rw [wedge_simple,evaluate_basic,evaluate_basic,evaluate_basic,smul_mul_assoc,
        mul_smul_comm,smul_smul]
      rfl

def ev (x : U) : Local U →ₐ[ℂ] Alg n :=
  AlgHom.ofLinearMap (evaluate U x)
    (by rw [← map_one (scalar U),scalar_eval,show (1 : Scalar U).val x = 1 from
          one_value x.property,one_smul])
    (fun a b ↦ wedge_eval a b _)

def pull (h : Substitution F U V) : Local V →ₐ[ℂ] Local U :=
  AlgHom.ofLinearMap h.pullForm
    (evaluate_ext fun x hx ↦ by
      rw [h.pullForm_apply _ hx,show evaluate V (F x) 1 = 1 from map_one (ev ⟨_,h.2 hx⟩),
        map_one]
      exact (map_one (ev ⟨_,hx⟩)).symm)
    (fun u v ↦ evaluate_ext fun x hx ↦ by
      rw [h.pullForm_apply _ hx,wedge_eval,map_mul,wedge_eval,
        h.pullForm_apply _ hx,h.pullForm_apply _ hx])

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
