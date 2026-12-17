module

public import ANNS.ChapterIII.CorrectionScalar
public import ANNS.ChapterIII.HolomorphicCoordinates

/-! # ANNS III.1.14. The biholomorphic polynomial and its real second derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

open Jet NormalCoordinates

namespace Adapted

variable (A : Adapted ρ x r)

def B : Bilin (m+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (A.Q u).smulRight (I • A.b)
      map_add' := by
        intro u w
        apply ContinuousLinearMap.ext
        intro v
        simp only [map_add,ContinuousLinearMap.smulRight_apply,add_apply,add_smul]
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro v
        simp only [RingHom.id_apply,map_smul,ContinuousLinearMap.smulRight_apply,
          smul_apply,smul_eq_mul,mul_smul] }

theorem B_apply (u v : H (m+1)) : A.B u v = A.Q u v • I • A.b := rfl

theorem B_symm (hr : ContDiffAt ℝ 2 ρ x) (u v : H (m+1)) :
    A.B u v = A.B v u := by rw [B_apply,B_apply,A.Q_symm hr]

theorem derivative_B (hr : DifferentiableAt ℝ ρ x) (u v : H (m+1)) :
    fderiv ℝ ρ x (A.B u v) = -(A.Q u v).re := by
  have h : del ρ x (A.B u v) = A.Q u v * (I * (I/2)) := by
    rw [B_apply,map_smul,map_smul,del_b,smul_eq_mul,smul_eq_mul]
  rw [partial_eq hr,← mul_div_assoc,I_mul_I] at h
  have he := congrArg Complex.re h
  simp [div_eq_mul_inv] at he
  linarith

def chart : H (m+1) → H (m+1) := polynomial x A.L.toContinuousLinearMap A.B

theorem chart_zero : A.chart 0 = x := polynomial_zero ..

theorem chart_smooth (w : H (m+1)) {k : ℕ∞ω} : ContDiffAt ℝ k A.chart w :=
  ((polynomial_analytic x A.L.toContinuousLinearMap A.B w).contDiffAt).restrict_scalars ℝ

theorem chart_deriv : fderiv ℝ A.chart 0 = A.L.toContinuousLinearMap.restrictScalars ℝ := by
  have h := ((polynomial_analytic x A.L.toContinuousLinearMap A.B 0).differentiableAt
    |>.hasFDerivAt.restrictScalars ℝ).fderiv
  rwa [jacobian_zero] at h

theorem chart_second (hr : ContDiffAt ℝ 2 ρ x) (u v : H (m+1)) :
    sndD A.chart 0 u v = A.B u v := by
  have he : (fun y ↦ fderiv ℝ A.chart y v) =
      (fun y ↦ A.L v + A.B.flip v y) := by
    funext y
    have h := ((polynomial_analytic x A.L.toContinuousLinearMap A.B y).differentiableAt
      |>.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [chart,h,polynomial_deriv x _ (A.B_symm hr)]
    rfl
  rw [← eval_fderiv (A.chart_smooth 0),he,
    (((A.B.flip v).hasFDerivAt.restrictScalars ℝ).const_add _).fderiv]
  rfl

theorem chart_coordinates (w : H (m+1)) (i : Fin (m+1)) :
    A.chart w i = x i + (∑ j : Fin m, A.U.val i j.castSucc * w j.castSucc) +
      A.τ * A.U.val i (Fin.last m) * w (Fin.last m) +
      ∑ p, ∑ q, ((1/2:ℂ) * A.B (e p) (e q) i) * w p * w q := by
  rw [chart,polynomial_coordinates,LinearMap.toMatrix'_mulVec]
  change x i + A.L w i + _ = _
  rw [A.L_coordinates,← add_assoc (x i)]

theorem chart_inverse :
    ∃ Φ : OpenPartialHomeomorph (H (m+1)) (H (m+1)),
      (Φ : H (m+1) → H (m+1)) = A.chart ∧ 0 ∈ Φ.source ∧ Φ 0 = x ∧
      AnalyticOnNhd ℂ Φ Φ.source ∧ AnalyticOnNhd ℂ Φ.symm Φ.target :=
  analytic_polynomial_chart x A.L A.B

end Adapted

end ANNS.ChapterIII.Hypersurface
