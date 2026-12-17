module

public import ANNS.ChapterIII.CurveCoefficient
public import ANNS.ChapterIII.EuclideanPair

/-! # ANNS III.2.26. The Fubini–Study Hessian as an identity minus a rank-one operator -/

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

open Matrix

theorem fs_entry (z : H n) (i j : Fin n) : curvature 1 z i j =
    ((1 + (sq z : ℂ)) * (if i = j then (1:ℂ) else 0) - conj (z i) * z j) /
      (1 + (sq z : ℂ))^2 := by
  rw [curvature_entry (radial_pos _)]
  simp [radial]

theorem rank_one (z : H n) :
    curvature 1 z = ((radial 1 z : ℂ)^2)⁻¹ •
      ((radial 1 z : ℂ) • (1 : Mat n) - vecMulVec (star z) z) := by
  ext i j
  rw [curvature_entry (radial_pos _)]
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,vecMulVec_apply,Pi.star_apply,
    Complex.star_def,ofReal_one,one_mul,smul_eq_mul,div_eq_inv_mul]

theorem rank_one_product (z v : H n) :
    v ⬝ᵥ vecMulVec (star z) z *ᵥ star v = (‖star z ⬝ᵥ v‖^2 : ℝ) := by
  have he : vecMulVec (star z) z *ᵥ star v = (z ⬝ᵥ star v) • star z := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [he,dotProduct_smul,smul_eq_mul,dotProduct_comm v,
    show z ⬝ᵥ star v = conj (star z ⬝ᵥ v) by
      change _ = star (star z ⬝ᵥ v)
      rw [Matrix.star_dotProduct,star_star,dotProduct_comm]]
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem fs_h (z v : H n) :
    OneOne.h (curvature 1 z) v v =
      (((radial 1 z * sq v - ‖star z ⬝ᵥ v‖ ^ 2) / radial 1 z ^ 2 : ℝ) : ℂ) := by
  rw [h_matrix,rank_one,smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,
    dotProduct_smul,dotProduct_sub,dotProduct_smul,pairing_star,rank_one_product,
    smul_eq_mul,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_pow,Complex.ofReal_mul,div_eq_inv_mul]

end ANNS.ChapterIII.FubiniStudy
