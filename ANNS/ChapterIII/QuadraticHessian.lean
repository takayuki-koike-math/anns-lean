module

public import ANNS.ChapterIII.SquareDerivatives
public import ANNS.ChapterIII.LogarithmicHessian

/-! # ANNS III.2.23. Both signs of the radial quadratic polynomial -/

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

def radial (c : ℝ) (z : H n) := 1 + c * sq z

theorem radial_smooth (c : ℝ) : ContDiff ℝ ∞ (radial (n := n) c) :=
  contDiff_const.add (contDiff_const.mul smooth_sq)

theorem radial_diff (c : ℝ) (z : H n) :
    DifferentiableAt ℝ (fun w ↦ (radial c w : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z ((radial_smooth c).differentiable (by simp) z)

theorem radial_D (c : ℝ) (z : H n) (i : Fin n) :
    D (fun w ↦ (radial c w : ℂ)) z (e i) = c * conj (z i) := by
  simp only [radial,Complex.ofReal_add,Complex.ofReal_mul]
  rw [D_add_fun (g := fun w ↦ (c : ℂ) * (sq w : ℂ)) (differentiableAt_const _)
    ((differentiableAt_const (c : ℂ)).mul (coe_sq_diff z)),
    D_mul (differentiableAt_const _) (coe_sq_diff z),D_sq_e]
  simp [D]

theorem radial_Db (c : ℝ) (z : H n) (i : Fin n) :
    Db (fun w ↦ (radial c w : ℂ)) z (e i) = c * z i := by
  rw [Db_real (radial_diff c z),radial_D,map_mul,conj_ofReal,starRingEnd_self_apply]

theorem radial_hessian (c : ℝ) (z : H n) (i j : Fin n) :
    hessian (fun w ↦ (radial c w : ℂ)) z i j =
      c * (if i = j then (1 : ℂ) else 0) := by
  rw [hessian_apply]
  simp only [radial_Db]
  rw [D_mul (differentiableAt_const _) ((coord_deriv j z).differentiableAt.restrictScalars ℝ),
    D_holomorphic (coord_deriv j z).differentiableAt,(coord_deriv j z).fderiv]
  simp [D,e,Pi.single_apply,eq_comm]

end ANNS.ChapterIII.FubiniStudy
