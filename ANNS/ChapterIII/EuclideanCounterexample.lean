module

public import ANNS.ChapterIII.CoordinateNormLevi

/-! # ANNS III.2.76. A flat harmonic function on ℂ² with nonzero Levi matrix diag(1,−1). -/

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

def h : H 2 → ℂ := normCoord 0 - normCoord 1

theorem h_formula (z : H 2) : h z = (↑(‖z 0‖ ^ 2 - ‖z 1‖ ^ 2) : ℂ) := by
  rw [Complex.ofReal_sub]
  rfl

theorem h_smooth : ContDiff ℝ ∞ h := (normCoord_smooth _).sub (normCoord_smooth _)

theorem h_entry (z : H 2) (i j : Fin 2) :
    hessian h z i j = (if 0 = i ∧ 0 = j then 1 else 0) -
      (if 1 = i ∧ 1 = j then 1 else 0) := by
  have h₀ (k : Fin 2) : ContDiffAt ℝ 2 (normCoord k) z :=
    ((normCoord_smooth _).of_le (by simp)).contDiffAt
  change levi (normCoord 0 - normCoord 1) z (e i) (e j) = _
  rw [sub_eq_add_neg,← neg_one_smul ℂ (normCoord 1),
    add_levi (g := (-1:ℂ) • normCoord 1) (h₀ 0) (contDiffAt_const.smul (h₀ 1)),scale_levi _ (h₀ 1),
    normCoord_levi,normCoord_levi,neg_one_mul,sub_eq_add_neg]

theorem hessian_h (z : H 2) : hessian h z = !![1,0;0,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [h_entry]

theorem harmonic (z : H 2) : annsLaplacian h z = 0 := by
  rw [formula_36 (h_smooth.contDiffAt.of_le (by simp)),Matrix.trace,Fin.sum_univ_two]
  norm_num [Matrix.diag_apply,h_entry]

theorem not_pluriharmonic (z : H 2) : ¬At h z := by
  intro hp
  have e := congrArg (fun A : OneOne.Mat 2 ↦ A 0 0) (at_iff.mp hp).2
  norm_num [h_entry] at e

def u (z : H 2) : ℂ := (z 0).re

theorem linear_pluri (z : H 2) : At u z :=
  (holomorphic ((ContinuousLinearMap.proj 0 : H 2 →L[ℂ] ℂ).analyticAt z)).re

end ANNS.ChapterIII.Pluriharmonic.Metrics
