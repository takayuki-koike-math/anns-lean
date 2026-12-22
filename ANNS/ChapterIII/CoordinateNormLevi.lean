module

public import ANNS.ChapterIII.PluriharmonicParts
public import ANNS.ChapterIII.SquareDerivatives

/-! # ANNS III.2.76. The complex Hessian of one squared coordinate is the corresponding diagonal matrix unit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Metrics

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

open OneOne FubiniStudy

variable {n : ℕ}

def normCoord (i : Fin n) (z : H n) : ℂ := (↑(‖z i‖ ^ 2) : ℂ)

theorem normCoord_smooth (i : Fin n) : ContDiff ℝ ∞ (normCoord i) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) i).norm_sq ℂ)

theorem normCoord_D (i : Fin n) (z u : H n) : D (normCoord i) z u = u i * conj (z i) := by
  have he : normCoord i = (fun w : H n ↦ w i * conj (w i)) := by
    funext w
    rw [normCoord,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hd := (coord_deriv i z).differentiableAt.restrictScalars ℝ
  rw [he,D_mul hd (smooth_conj hd),D_conj hd,
    Db_holomorphic (coord_deriv i z).differentiableAt,map_zero,mul_zero,add_zero,
    D_holomorphic (coord_deriv i z).differentiableAt,(coord_deriv i z).fderiv]
  rfl

theorem normCoord_Db (i : Fin n) (z : H n) (j : Fin n) :
    Db (normCoord i) z (e j) = if i = j then z i else 0 := by
  have he : Db (normCoord i) z (e j) = conj (D (normCoord i) z (e j)) :=
    Db_real (f := fun w ↦ ‖w i‖ ^ 2) ((normCoord_smooth i).differentiable (by simp) z) (e j)
  rw [he,normCoord_D]
  by_cases hij : i = j <;> simp [e,hij]

theorem normCoord_levi (i : Fin n) (z : H n) (j k : Fin n) :
    levi (normCoord i) z (e j) (e k) = if i = j ∧ i = k then 1 else 0 := by
  rw [levi]
  by_cases h : i = k
  · simp only [normCoord_Db,h,ite_true]
    rw [D_holomorphic (coord_deriv k z).differentiableAt,(coord_deriv k z).fderiv]
    simp [e,Pi.single_apply]
  simp [normCoord_Db,h,D]

end ANNS.ChapterIII.Pluriharmonic.Metrics
