module

public import ANNS.ChapterIII.TripleBranches

/-! # ANNS III.2.92. The plane triple point and its homogeneous map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

def poly (x : H 2) : ℂ := x 0 * x 1 * (x 0 - x 1)

theorem coord (x : H 2) (i : Fin 2) : AnalyticAt ℂ (fun z : H 2 ↦ z i) x :=
  (ContinuousLinearMap.proj i : H 2 →L[ℂ] ℂ).analyticAt x

theorem poly_analytic (x : H 2) : AnalyticAt ℂ poly x :=
  ((coord x 0).mul (coord x 1)).mul ((coord x 0).sub (coord x 1))

theorem poly_zero : poly (0 : H 2) = 0 := by simp [poly]

theorem zero_iff : poly x = 0 ↔ x 0 = 0 ∨ x 1 = 0 ∨ x 0 = x 1 := by
  simp [poly,sub_eq_zero,or_assoc]

theorem poly_smul (a : ℂ) (x : H 2) : poly (a • x) = a^3 * poly x := by
  simp only [poly,Pi.smul_apply,smul_eq_mul]
  ring

def quartic (x : H 2) : H 2 := poly x • x

theorem quartic_analytic (x : H 2) : AnalyticAt ℂ quartic x :=
  (poly_analytic x).smul analyticAt_id

theorem quartic_smul (a : ℂ) (x : H 2) : quartic (a • x) = a^4 • quartic x := by
  ext i
  simp only [quartic,poly_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem poly_quartic (x : H 2) : poly (quartic x) = poly x ^ 4 := by
  rw [quartic,poly_smul,← pow_succ]

theorem quartic_ne (hx : poly x ≠ 0) (i : Fin 2) : quartic x i ≠ 0 := by
  refine mul_ne_zero hx ?_
  fin_cases i
  · exact fun h ↦ hx (zero_iff.mpr (Or.inl h))
  · exact fun h ↦ hx (zero_iff.mpr (Or.inr (Or.inl h)))

def eighth (x : H 2) : H 2 := fun i ↦ x i ^ 8

theorem eighth_analytic (x : H 2) : AnalyticAt ℂ eighth x :=
  (analyticAt_pi_iff (f := fun i w ↦ eighth w i)).mpr fun i ↦ (coord x i).pow _

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
