module

public import ANNS.ChapterIII.CurveFundamental

/-! # ANNS III.2.23. Equations (152) and (153), with the normalization of Remark III.2.24 -/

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

def scale : ℝ := (2 * Real.pi)⁻¹

theorem scale_pos : 0 < scale := inv_pos.mpr (by positivity)

theorem fs_coeff (z : H 1) :
    coefficient 1 scale z = 1 / (2*Real.pi*(1 + ‖z 0‖ ^ 2)^2) := by
  simp [coefficient,scale,radial,sq_one,div_eq_mul_inv,mul_comm]

theorem flat_coeff (z : H 1) :
    coefficient 0 (1/2) z = 1/2 := by simp [coefficient,radial_zero]

theorem poincare_coeff (z : H 1) :
    coefficient (-1) 2 z = 2 / (1 - ‖z 0‖ ^ 2)^2 := by
  simp [coefficient,radial,sq_one,sub_eq_add_neg]

theorem formula_152 (z : H 1) : thetaCoeff 1 scale z =
    ((2 / (1 + ‖z 0‖ ^ 2)^2 : ℝ) : ℂ) • volume 1 := by
  rw [thetaCoeff_eq scale_pos (radial_pos z),radial,sq_one,one_mul,mul_one]

theorem flat (z : H 1) : thetaCoeff 0 (1/2) z = 0 := by
  rw [thetaCoeff_eq (by norm_num) (by rw [radial_zero]; norm_num)]
  simp

theorem formula_153 {z : H 1} (hz : ‖z 0‖ < 1) : thetaCoeff (-1) 2 z =
    ((-2 / (1 - ‖z 0‖ ^ 2)^2 : ℝ) : ℂ) • volume 1 := by
  rw [thetaCoeff_eq (by norm_num) ((disk_iff z).mpr hz)]
  simp [radial,sq_one,sub_eq_add_neg]

theorem fs_ratio (z : H 1) :
    thetaCoeff 1 scale z = ((4 * Real.pi : ℝ) : ℂ) • omegaCoeff 1 scale z := by
  rw [proportional scale_pos (radial_pos z)]
  have ht : 2 * 1 / scale = 4 * Real.pi := by unfold scale; rw [div_inv_eq_mul]; ring
  rw [ht]

theorem poincare_ratio {z : H 1} (hz : ‖z 0‖ < 1) :
    thetaCoeff (-1) 2 z = -omegaCoeff (-1) 2 z := by
  rw [proportional (by norm_num) ((disk_iff z).mpr hz)]
  norm_num

theorem remark_2_24 (z : H 1) :
    thetaCoeff 1 scale z = ((4 * Real.pi : ℝ) : ℂ) • omegaCoeff 1 scale z ∧
    thetaCoeff 0 (1/2) z = 0 ∧
    (‖z 0‖ < 1 → thetaCoeff (-1) 2 z = -omegaCoeff (-1) 2 z) :=
  ⟨fs_ratio z,flat z,poincare_ratio⟩

end ANNS.ChapterIII.FubiniStudy
