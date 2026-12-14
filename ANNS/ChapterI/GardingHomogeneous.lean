module

public import ANNS.ChapterI.GardingSymbol

/-! # Unit sphere positivity controls every order m Fourier jet
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}


theorem strong_bound (hm : 0 < m) (h : StrongAt A x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : Chart n) (v : Fiber r),
      ‖ξ‖ ^ (2*m) * ‖v‖^2 ≤ C * strongValue A x ξ v := by
  obtain ⟨C,hC,hh⟩ := strong_unit h
  refine ⟨C,hC,fun ξ v ↦ ?_⟩
  have hm' : 2*m ≠ 0 := by omega
  by_cases hξ : ξ = 0
  · have hz := strong_rescale A x ξ v 0 1
    simp only [zero_smul,Complex.ofReal_one,one_smul,zero_pow hm',zero_mul] at hz
    rw [hξ,norm_zero,zero_pow hm',zero_mul,hz,mul_zero]
  by_cases hv : v = 0
  · simp [hv,strongValue]
  let u := ‖ξ‖⁻¹ • ξ
  let w := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hx := norm_pos_iff.mpr hξ
  have hy := norm_pos_iff.mpr hv
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hy.ne']
  have ht := strong_rescale A x u w ‖ξ‖ ‖v‖
  rw [show ‖ξ‖ • u = ξ from smul_inv_smul₀ hx.ne' _,
    show (‖v‖ : ℂ) • w = v by simp [w,smul_inv_smul₀ hy.ne']] at ht
  rw [ht,mul_left_comm C]
  exact le_mul_of_one_le_right (by positivity) (hh u w hu hw)

theorem strong_jet (hm : 0 < m) (h : StrongAt A x) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ξ : Chart n) (v : Fiber r) (α : MultiIndex n m) (a : Fin r),
      ‖angularUnit ^ m * monomial α (realCovector ξ) * v a‖ ^ 2 ≤ D * strongValue A x ξ v := by
  obtain ⟨C,hC,hc⟩ := strong_bound hm h
  refine ⟨‖angularUnit ^ m‖^2 * C, mul_pos (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (pow_ne_zero m angularUnit_ne))) hC,?_⟩
  intro ξ v α a
  rw [mul_assoc,norm_mul,norm_mul,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (hc ξ v)
  rw [mul_pow,mul_comm 2 m,pow_mul]
  gcongr
  · exact monomial_le α ξ
  · exact norm_le_pi_norm v a

end ANNS.EllipticLocal
