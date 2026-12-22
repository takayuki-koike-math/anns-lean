module

public import ANNS.ChapterI.AnnularLaurent
public import Oka.Circle

/-! # ANNS III.2.205–207. Extracting a signed coefficient by a continuous circle functional -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}

abbrev Loop (R : ℝ) := sphere (0 : ℂ) R

def scale : ℂ := 2 * Real.pi * Complex.I

theorem scale_ne : scale ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem scale_norm : ‖scale‖ = 2 * π := by
  rw [scale,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num

theorem nz (hR : 0 < R) {z : ℂ} (hz : z ∈ Loop R) : z ≠ 0 :=
  norm_pos_iff.mp (hR.trans_eq (mem_sphere_zero_iff_norm.mp hz).symm)

def coefficient (R : ℝ) (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  cauchy (fun z => z ^ (-n) * f z) R 0

def integrate (hR : 0 < R) : C(↥(Loop R),ℂ) →L[ℂ] ℂ :=
  scale⁻¹ • circleFunctional 0 R hR.le

theorem integrate_eq (hR : 0 < R) (v : C(↥(Loop R),ℂ)) (f : ℂ → ℂ)
    (h : ∀ z (hz : z ∈ Loop R), v ⟨z,hz⟩ = z ^ (-n-1) * f z) :
    integrate hR v = coefficient R f n := by
  change scale⁻¹ * circleFunctional 0 R hR.le v = _
  rw [circleFunctional_eq 0 R hR.le v (fun z => (z-0)⁻¹ • (z ^ (-n) * f z))]
  · rfl
  intro z hz
  rw [h,sub_zero,smul_eq_mul,zpow_sub₀ (nz hR hz),zpow_one,div_eq_mul_inv]
  ring

def monomial (hR : 0 < R) (k : ℤ) : C(↥(Loop R),ℂ) :=
  ⟨fun z => z.val ^ k,continuous_subtypeVal.zpow₀ k fun z => Or.inl (nz hR z.property)⟩

theorem integrate_monomial (hR : 0 < R) (k : ℤ) :
    integrate hR (monomial hR k) = if k = -1 then 1 else 0 := by
  change scale⁻¹ * circleFunctional 0 R hR.le (monomial hR k) = _
  rw [circleFunctional_eq 0 R hR.le _ (fun z => (z-0) ^ k) (by intro z hz; rw [sub_zero]; rfl)]
  split
  · rename_i e
    rw [e]
    simp only [zpow_neg_one]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR)]
    exact inv_mul_cancel₀ scale_ne
  · rename_i e
    rw [circleIntegral.integral_sub_zpow_of_ne e,mul_zero]

theorem coefficient_bound (hR : 0 < R) (n : ℤ) {M : ℝ}
    (h : ∀ z ∈ Loop R, ‖f z‖ ≤ M) : ‖coefficient R f n‖ ≤ M * R ^ (-n) := by
  have h' := circleIntegral.norm_integral_le_of_norm_le_const (c := (0:ℂ)) (R := R)
    (f := fun z => (z-0)⁻¹ • (z ^ (-n) * f z)) (C := R⁻¹ * (R ^ (-n) * M)) hR.le (by
      intro z hz
      rw [sub_zero,norm_smul,norm_inv,norm_mul,norm_zpow,mem_sphere_zero_iff_norm.mp hz]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z hz)
        (by positivity)) (by positivity))
  unfold coefficient cauchy
  rw [norm_mul,norm_inv,← show scale = 2 * Real.pi * Complex.I from rfl,scale_norm]
  refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (2 * π)⁻¹)).trans_eq ?_
  have hp := Real.pi_pos
  field_simp

end ANNS.ChapterIII.FiberExpansion.Laurent
