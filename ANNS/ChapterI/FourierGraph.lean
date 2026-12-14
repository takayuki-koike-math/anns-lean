module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Trace
public import ANNS.ChapterI.TVSComplements

/-! # ANNS I.6.7 — projection bounds for normalized Fourier graphs
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology
open scoped ENNReal

namespace ANNS.Uncomplemented
open Module

variable {n : ℕ} [NeZero n]
abbrev Block (n : ℕ) := ZMod n → ℂ

/-- Normalized discrete Fourier transform between two copies of the sup-norm block. -/
def transform (n : ℕ) [NeZero n] : Block n ≃ₗ[ℂ] Block n :=
  ZMod.dft.trans (LinearEquiv.smulOfNeZero ℂ _ (Real.sqrt n : ℂ)⁻¹ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr (NeZero.pos n))).ne')))

theorem column (i : ZMod n) :
    ‖transform n (Pi.single i 1)‖ ≤ (Real.sqrt n)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  change ‖(Real.sqrt n : ℂ)⁻¹ * ZMod.dft (Pi.single i (1 : ℂ)) j‖ ≤ _
  rw [ZMod.dft_apply, Finset.sum_eq_single i]
  · simp [ZMod.stdAddChar_apply,abs_of_nonneg (Real.sqrt_nonneg _)]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem inverse_column (i : ZMod n) :
    ‖(transform n).symm (Pi.single i 1)‖ ≤ (Real.sqrt n)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  change ‖ZMod.dft.symm (((Real.sqrt n : ℂ)⁻¹)⁻¹ • (Pi.single i 1 : Block n)) j‖ ≤ _
  rw [inv_inv,map_smul,Pi.smul_apply,ZMod.invDFT_apply,Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same,smul_eq_mul,mul_one,norm_mul,norm_inv,ZMod.stdAddChar_apply,
      Circle.norm_coe,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := Real.mul_self_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
    apply le_of_eq
    field_simp
    nlinarith
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem trace_bound (A : Module.End ℂ (Block n)) (r : ℝ)
    (h : ∀ i, ‖A (Pi.single i 1)‖ ≤ r) :
    ‖LinearMap.trace ℂ _ A‖ ≤ n * r := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ZMod n)), Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  have hb (i : ZMod n) : ‖(LinearMap.toMatrix (Pi.basisFun ℂ (ZMod n))
      (Pi.basisFun ℂ (ZMod n)) A).diag i‖ ≤ r := by
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
    exact (norm_le_pi_norm _ _).trans (h i)
  simpa [ZMod.card] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hb i)

end ANNS.Uncomplemented
