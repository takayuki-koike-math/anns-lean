module

public import ANNS.ChapterIII.CurveCoefficient
public import ANNS.ChapterIII.FundamentalForm
public import ANNS.ChapterIII.OnePositive

/-! # ANNS III.2.23. One-variable real metric and fundamental form -/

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

theorem h_matrixOne (t : ℝ) (u v : H 1) :
    h (matrixOne t) u v = t * (u 0 * conj (v 0)) := by
  simp only [h_matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_one,Pi.star_apply,
    Complex.star_def,matrixOne]
  ring

theorem g_matrixOne (t : ℝ) (u v : H 1) :
    g (matrixOne t) u v = 2*t*((u 0).re * (v 0).re + (u 0).im * (v 0).im) := by
  rw [g_eq,h_matrixOne]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im]
  ring

theorem pp_matrixOne (t : ℝ) :
    ppForm singleRow (matrixOne t) = (t : ℂ) • volume 1 := by
  rw [ppForm_top]
  congr 1
  simp [Positivity.value,matrixOne,singleRow,Matrix.one_apply]

def omegaCoeff (c t : ℝ) (z : H 1) : Alg 1 :=
  ppForm singleRow (matrixOne (coefficient c t z))

theorem omegaCoeff_eq (c t : ℝ) (z : H 1) :
    omegaCoeff c t z = (coefficient c t z : ℂ) • volume 1 := pp_matrixOne _

def thetaCoeff (c t : ℝ) (z : H 1) : Alg 1 :=
  ppForm singleRow (hessian (fun y ↦ ((-Real.log (coefficient c t y) : ℝ) : ℂ)) z)

theorem thetaCoeff_eq {c t : ℝ} {z : H 1} (ht : 0 < t) (hz : 0 < radial c z) :
    thetaCoeff c t z = ((2*c / radial c z ^ 2 : ℝ) : ℂ) • volume 1 := by
  rw [thetaCoeff,coeff_hessian ht hz,pp_matrixOne]

theorem proportional {c t : ℝ} {z : H 1} (ht : 0 < t) (hz : 0 < radial c z) :
    thetaCoeff c t z = ((2*c/t : ℝ) : ℂ) • omegaCoeff c t z := by
  rw [thetaCoeff_eq ht hz,omegaCoeff_eq,smul_smul,← Complex.ofReal_mul,coefficient]
  congr 2
  field_simp

end ANNS.ChapterIII.FubiniStudy
