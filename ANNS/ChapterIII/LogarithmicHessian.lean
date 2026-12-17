module

public import ANNS.ChapterIII.LineCurvature

/-! # ANNS III.2.23. Hessian of a logarithm from the exponential identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.FubiniStudy

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ComplexOrder Matrix

theorem log_hessian {f g : Scalar U} (he : ∀ z ∈ U, f.val z = exp (g.val z))
    (hx : x ∈ U) (i j : Fin n) :
    hessian g.val x i j =
      (f.val x * hessian f.val x i j - D f.val x (e i) * Db f.val x (e j)) /
        (f.val x)^2 := by
  have hd := congrArg (fun a : Scalar U ↦ a.val x) (partial_exp he .anti j)
  change (partialOp (direction U) .anti j f).val x =
    f.val x * (partialOp (direction U) .anti j g).val x at hd
  rw [partial_anti _ _ hx,partial_anti _ _ hx] at hd
  have hh : hessian f.val x i j =
      D f.val x (e i) * Db g.val x (e j) + f.val x * hessian g.val x i j := by
    rw [← hessian_entry f hx,partial_exp he .anti,partial_mul]
    change (partialOp (direction U) .hol i f).val x *
      (partialOp (direction U) .anti j g).val x +
      f.val x * (partialOp (direction U) .hol i (partialOp (direction U) .anti j g)).val x = _
    rw [partial_hol _ _ hx,partial_anti _ _ hx,hessian_entry g hx]
  have hn : f.val x ≠ 0 := (he x hx).symm ▸ exp_ne_zero _
  rw [hh,hd]
  field_simp
  ring

theorem hessian_affine {f g : Scalar U} (c d : ℂ)
    (he : ∀ z ∈ U, g.val z = c * f.val z + d) (hx : x ∈ U) :
    hessian g.val x = c • hessian f.val x := by
  have h : g = c • f + d • (1 : Scalar U) := by
    apply scalar_ext
    intro z hz
    change g.val z = c * f.val z + d * (oneScalar U).val z
    rw [he _ hz,one_value hz,mul_one]
  have h1 (t : Side) (j : Fin n) : partialOp (direction U) t j (1 : Scalar U) = 0 := by
    have e := partial_mul (1 : Scalar U) 1 t j
    rw [one_mul,mul_one,one_mul] at e
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))
  subst g
  apply Matrix.ext
  intro i j
  rw [← hessian_entry _ hx,map_add,map_smul,map_smul,h1,smul_zero,add_zero,map_smul]
  exact congrArg (c * ·) (hessian_entry f hx i j)

end ANNS.ChapterIII.FubiniStudy
