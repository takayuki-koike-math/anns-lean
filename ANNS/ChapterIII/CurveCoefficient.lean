module

public import ANNS.ChapterIII.RadialPotential

/-! # ANNS III.2.23. A common positive coefficient for the three curve metrics -/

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

theorem radial_pos (z : H n) : 0 < radial 1 z := by
  simp only [radial, one_mul]
  exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

theorem radial_zero (z : H n) : radial 0 z = 1 := by simp [radial]

theorem disk_iff (z : H 1) : 0 < radial (-1) z ↔ ‖z 0‖ < 1 := by
  rw [radial,sq_one,neg_one_mul,← sub_eq_add_neg,sub_pos]
  constructor <;> intro h <;> nlinarith [norm_nonneg (z 0)]

def coefficient (c t : ℝ) (z : H 1) := t / radial c z ^ 2

theorem coeff_pos {c t : ℝ} {z : H 1} (ht : 0 < t) (hz : 0 < radial c z) :
    0 < coefficient c t z := div_pos ht (pow_pos hz _)

theorem coeff_smooth (c t : ℝ) :
    ContDiffOn ℝ ∞ (coefficient c t) (region c 1) :=
  contDiffOn_const.div ((radial_smooth c).contDiffOn.pow 2)
    (fun _ hz ↦ pow_ne_zero _ (ne_of_gt hz))

theorem coeff_weight {c t : ℝ} {z : H 1} (ht : 0 < t) (hz : 0 < radial c z) :
    -Real.log (coefficient c t z) = 2*potential c z + -Real.log t := by
  rw [coefficient,Real.log_div ht.ne' (pow_ne_zero _ hz.ne'),Real.log_pow,potential]
  push_cast
  ring

def matrixOne (u : ℝ) : Mat 1 := fun _ _ ↦ (u : ℂ)

theorem coeff_hessian {c t : ℝ} {z : H 1} (ht : 0 < t) (hz : 0 < radial c z) :
    hessian (fun y ↦ ((-Real.log (coefficient c t y) : ℝ) : ℂ)) z =
      matrixOne (2*c / radial c z ^ 2) := by
  have h : (fun y ↦ ((-Real.log (coefficient c t y) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      (fun y ↦ ((2 * potential c y + - Real.log t : ℝ) : ℂ)) := by
    filter_upwards [(region c 1).isOpen.eventually_mem hz] with w hw
    rw [coeff_weight ht hw]
  rw [hessian_congr h,affine_hessian hz]
  apply Matrix.ext
  intro i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0,Matrix.smul_apply,smul_eq_mul,
    curvature_curve hz]
  simp only [matrixOne,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,mul_div_assoc]

end ANNS.ChapterIII.FubiniStudy
