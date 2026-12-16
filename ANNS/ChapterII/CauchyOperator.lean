module

public import ANNS.ChapterII.CauchyTruncation
public import ANNS.ChapterII.CauchyTransform

/-! # ANNS Exercise II.1(i). A normalized right inverse on the plane -/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Topology TopologicalSpace ANNS.OneVariable ANNS.OneVariable.Radial

namespace ANNS.ChapterII

open scoped ContDiff Laplacian ComplexConjugate

namespace CauchyOperator

/-- The integral from the statement, with Lebesgue area measure on the complex plane. -/
def P (φ : ℂ → ℂ) (c : ℂ) :=
  -(Real.pi:ℂ)⁻¹ * ∫ z, φ z * ((z-c)⁻¹ - z⁻¹)

variable {φ : ℂ → ℂ}

theorem P_eq (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    P φ = fun c ↦ (Real.pi:ℂ)⁻¹ * (transform φ c - transform φ 0) := by
  funext c
  have h := kernel_test 0 hφ hk
  simp only [sub_zero] at h
  have e (z : ℂ) : φ z * ((z-c)⁻¹ - z⁻¹) = (z-c)⁻¹ * φ z - z⁻¹ * φ z := by ring
  simp only [P,e,integral_sub (kernel_test c hφ hk) h,transform_eq,sub_zero]
  ring

theorem P_smooth (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) : ContDiff ℝ ∞ (P φ) := by
  rw [P_eq hφ.continuous hk]
  exact contDiff_const.mul ((transform_smooth hφ hk).sub contDiff_const)

@[simp] theorem P_zero (f : ℂ → ℂ) : P f 0 = 0 := by simp [P]

theorem P_rightInverse (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    barred (P φ) = φ := by
  let ψ : Test (⊤ : Opens ℂ) := ⟨φ, hφ, hk, Set.subset_univ _⟩
  funext c
  have hd : DifferentiableAt ℝ (fun z ↦ transform φ z - transform φ 0) c :=
    ((transform_smooth hφ hk).differentiable (by simp) c).sub_const _
  calc
    _ = (Real.pi:ℂ)⁻¹ * barred (transform φ) c := by
      rw [P_eq hφ.continuous hk]
      simp only [barred,D,fderiv_const_mul hd,fderiv_sub_const,
        smul_apply,smul_eq_mul]
      ring
    _ = φ c := by
      change (Real.pi:ℂ)⁻¹ * barred (transform ψ) c = ψ c
      rw [barred_transform,transform_eq,kernel_dbar,neg_mul,neg_neg,inv_mul_cancel_left₀
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

theorem exercise_II_1_i (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (P φ) ∧ P φ 0 = 0 ∧ barred (P φ) = φ :=
  ⟨P_smooth hφ hk,P_zero φ,P_rightInverse hφ hk⟩

end CauchyOperator

end ANNS.ChapterII
