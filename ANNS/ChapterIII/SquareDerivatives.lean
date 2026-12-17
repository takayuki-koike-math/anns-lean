module

public import ANNS.ChapterIII.EuclideanSquare

/-! # ANNS III.2.23. Wirtinger derivatives of the Euclidean quadratic form -/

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

theorem coe_sq_diff (z : H n) : DifferentiableAt ℝ (fun w ↦ (sq w : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z (smooth_sq.differentiable (by simp) z)

theorem D_sq (z u : H n) :
    D (fun w ↦ (sq w : ℂ)) z u = ∑ i, u i * conj (z i) := by
  simp_rw [sq_coe]
  have hd (i : Fin n) := (coord_deriv i z).differentiableAt.restrictScalars ℝ
  rw [D_sum (a := fun i (w : H n) ↦ w i * conj (w i))
    (fun i ↦ (hd i).mul (smooth_conj (hd i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_mul (hd i) (smooth_conj (hd i)),D_conj (hd i),
    Db_holomorphic (coord_deriv i z).differentiableAt,map_zero,mul_zero,add_zero,
    D_holomorphic (coord_deriv i z).differentiableAt,(coord_deriv i z).fderiv]
  rfl

theorem D_sq_e (z : H n) (i : Fin n) :
    D (fun w ↦ (sq w : ℂ)) z (e i) = conj (z i) := by
  rw [D_sq]
  simp [e,Pi.single_apply]

theorem Db_real {f : H n → ℝ} (hf : DifferentiableAt ℝ (fun w ↦ (f w : ℂ)) x) (u : H n) :
    Db (fun w ↦ (f w : ℂ)) x u = conj (D (fun w ↦ (f w : ℂ)) x u) := by
  simpa only [Complex.conj_ofReal] using Db_conj hf u

theorem Db_sq_e (z : H n) (i : Fin n) :
    Db (fun w ↦ (sq w : ℂ)) z (e i) = z i := by
  rw [Db_real (coe_sq_diff z),D_sq_e,starRingEnd_self_apply]

end ANNS.ChapterIII.FubiniStudy
